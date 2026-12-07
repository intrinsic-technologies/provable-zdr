import ProvableZdr.Gate.Proof.Sub.ChildSetup.SpaceParents
import ProvableZdr.Gate.Proof.Sub.ChildSetup.SpaceOwners

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.GateSpace
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls KernelFrame ChildExecPath

private theorem limit {s : KernelState} {sid tid answers r} (old : GateSpace sid s.external)
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external tid)
    (nr : Engine.syscallNumber call.entry.context = 302)
    (raw : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : GateSpace sid r.kernel := by
  let Safe := fun k => GateSpace sid k ∧ VM.NoKvm k
  have initial : Safe s.external := ⟨old, mi.pid1.noKvm⟩
  rw [nr] at raw
  suffices Safe r.kernel from this.1
  apply Walk.returning_noKvm initial (fun x => x.2)
    (f := fun a => growingStacks (Prlimit64.execute (.decode a))) rfl _ raw
  intro ctx last v held run
  apply stack_retries (Q := fun _ k => Safe k) _ run
  intro c next out growth inner
  have free : VM.NoKvm c.kernel := growth.induct_state held.2 (by
    intro k id st n m hit prev
    unfold StackGrowth.grow
    split <;> exact ⟨prev.files,prev.vms⟩)
  apply prlimit_body (Φ := Safe) _ _ _ ⟨held.1.grows growth,free⟩ inner
  · intro k u addr bytes copy before
    have edits := StoreEdits.copy copy
    refine ⟨before.1.stores edits, ?_⟩
    cases Procs.MemoryFrame.of_stores edits
    exact ⟨before.2.files,before.2.vms⟩
  · intro k pid resource limit before
    exact ⟨before.1,⟨before.2.files,before.2.vms⟩⟩

/-- The only gate syscall that can install a new image is execve. -/
def ExecPreserves : Prop :=
  ∀ {h s w sid tid answers r}, GateSpace sid s.external → sid ≠ ⟨0⟩ →
    Invariant installed h s w → SourceFacts h s → tid ≠ pid1 →
    (call : KernelData.PendingSyscall s.external tid) → childExecutable s tid ≠ some 4 →
    s.external.pendingSyscall? tid = some call → Engine.syscallNumber call.entry.context = 59 →
    Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r → GateSpace sid r.kernel

theorem step {h s w sid d u es} (exec : ExecPreserves) (off : sid ≠ ⟨0⟩)
    (inv : Invariant installed h s w) (src : SourceFacts h s) (old : GateSpace sid s.external)
    (accepted : Engine.step P s d = .next u es) : GateSpace sid u.external := by
  have mi := src.machine
  cases d with
  | run i => exact old.run mi accepted
  | resume tid a => exact old.resume mi accepted
  | schedule tid => exact old.of_eq (by simp only [KernelData.space?,(KernelFrame.schedule mi accepted).stored.spaces])
  | network sock event => exact old.of_eq (by simp only [KernelData.space?,(network_child_tables accepted).2.1])
  | trigger _ _ | externalPipeEnd _ | reapExternal _ => exact False.elim (KernelFrame.accepted mi accepted)
  | reply answers =>
    cases KernelFrame.reply mi accepted with
    | @syscall tid call r pending ran done_ =>
      suffices afterCall : GateSpace sid r.kernel from afterCall.of_eq (by
        simp only [KernelData.space?,(handler_storage_all mi call pending ran done_).spaces])
      by_cases same : tid = pid1
      · subst tid
        exact old.parent off inv src call ran
      by_cases image : childExecutable s tid = some 4
      · exact old.engine off inv src same call image ran
      have listed := (mi.childCalls.gate.pending tid same call image).allowed
      by_cases admin : (Engine.syscallNumber call.entry.context).toNat ∈ [3,33,34,41,117,119]
      · exact old.of_eq (by simp only [KernelData.space?,(SameMemory.handler mi call admin ran).1.spaces])
      have rest := (show ∀ n ∈ childGateNumbers, n ∉ [3,33,34,41,117,119] → n ∈ [1,59,231,302] by decide)
        _ listed admin
      simp only [List.mem_cons,List.not_mem_nil,or_false] at rest
      rcases rest with n | n | n | n
      · exact old.io mi call (by simp [n]) ran
      · exact exec old off inv src same call image pending (BitVec.eq_of_toNat_eq n) ran
      · exact old.exitGroup mi (src.extra.prefixData mi) call same (BitVec.eq_of_toNat_eq n) ran
      · exact limit old mi call (BitVec.eq_of_toNat_eq n) ran
    | @exit tid t work r current found phase ran done_ =>
      have other : tid ≠ pid1 := by
        rintro rfl
        obtain ⟨p,atInit,_,alive,_⟩ := mi.pid1.pid1Process.task
        cases Option.some.inj (found.symm.trans atInit)
        simp [Task.exitWork,phase] at alive
      exact old.exitStage mi other current found phase ran done_
    | start _ found phase => exact (src.extra.prefixRest.noStarting _ _ _ _ found phase).elim

theorem carried {h s w sid} (exec : ExecPreserves) (off : sid ≠ ⟨0⟩)
    (inv : Invariant installed h s w) (src : SourceFacts h s) : GateSpace sid s.external := by
  apply SourceFacts.carried (X := fun _ s => GateSpace sid s.external) _ (step exec off) inv src
  intro b s _ loaded
  obtain ⟨arg,config,choice,_,initial,_⟩ := (Control.ImageLayout.boot loaded).source
  change s = Loader.build P Qemu.image arg config choice pid1 at initial
  rw [initial]
  intro sp hit
  change ((∅ : Std.TreeMap AddressSpaceId AddressSpace).insert ⟨0⟩ _)[sid]? = some sp at hit
  rw [Std.TreeMap.getElem?_insert,ite_eq_right (fun eq => off (Std.LawfulEqCmp.eq_of_compare eq).symm)] at hit
  contradiction

theorem omits_of_exec {h s w} (exec : ExecPreserves) (inv : Invariant installed h s w) (src : SourceFacts h s)
    {tid t sp} (other : tid ≠ pid1) (row : s.external.task? tid = some t) (gate : childExecutable s tid ≠ some 4)
    (mapped : s.external.space? t.space = some sp) : Fields.File7.OmitsModel s.external t.space := by
  have held := carried exec (src.machine.peerPages.2.peers _ _ other row).1 inv src
  have noFile := held sp mapped (by simpa only [childExecutable,row,mapped,Option.bind_some] using gate)
  intro dst found pair mem page tag
  cases Option.some.inj (mapped.symm.trans found)
  have entry := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
  rw [LinuxUserProofs.Memory.getElem?_mappings] at entry
  exact nomatch (ParentBssValid.mapping_noFile noFile entry).symm.trans tag

end ProvableZdr.Gate.Proof.Sub.ChildSetup.GateSpace
