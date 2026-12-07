import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ArgumentLiterals
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.Body
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.Saved

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs Extra Extra.ChildTrack

def argvBase : Nat := 0x447bb0

def slotValue (j : Fin 13) : Nat :=
  if h : j.val < 12 then argAddress ⟨j.val,h⟩ else 0

abbrev execWrapperPcs := ChildService.exec.wrapper.pcs

/-- The number of initialized pointer slots before this instruction. -/
def argvDepth (pc : Nat) : Nat :=
  if 0x4045fe ≤ pc ∧ pc < 0x40469a then (pc - 0x4045fe)/12
  else if pc ∈ [0x40469a,0x4046a2,0x4046a6,0x4046ae] ++ execWrapperPcs then 13 else 0

def slotAddress (j : Fin 13) := argvBase + 8*j.val

def ArgvSlots (s : KernelState) (tid : Tid) (n : Nat) : Prop :=
  ∀ j : Fin 13, j.val < n → taskBytes s tid (slotAddress j) (leBytes 8 (slotValue j))

theorem ArgvSlots.of_reads {s u tid n} (old : ArgvSlots s tid n)
    (read : ∀ a, taskByte u tid a = taskByte s tid a) : ArgvSlots u tid n :=
  fun j hj k hk => (read _).trans (old j hj k hk)

def argvUses : List Nat := 0x4046ae :: execWrapperPcs
def envUses : List Nat := execWrapperPcs.tail

structure ArgRow (s : KernelState) (tid : Tid) (r : Extra.Resume) : Prop where
  «slots» : ArgvSlots s tid (argvDepth r.pc)
  argv : r.pc ∈ argvUses → r.ctx.get .rsi = 0x447bb0
  env : r.pc ∈ envUses → r.ctx.get .rdx = 0x4070d8

abbrev argsInactive (pc : Nat) := argvDepth pc = 0 ∧ pc ∉ argvUses ∧ pc ∉ envUses

theorem ArgRow.inactive {s tid r} (off : argsInactive r.pc) : ArgRow s tid r :=
  ⟨fun j h => (Nat.not_lt_zero j.val (off.1 ▸ h)).elim,
   fun h => (off.2.1 h).elim,fun h => (off.2.2 h).elim⟩

def ArgRows (s : KernelState) (tid : Tid) : Prop := ∀ r, taskResume? s tid = some r → ArgRow s tid r

theorem ArgRows.born {pre f tid p} (birth : Birth pre f tid p) (fork : PendingForkAt f.before) : ArgRows f.after tid := by
  obtain ⟨call,_,nr,t,found,parked⟩ := birth.2.2.2.1
  obtain ⟨_,before,phase⟩ := pendingSyscall_lookup call
  have pc := (fork _ _ before phase nr).2.1
  intro r shown
  simp only [taskResume?,found,Option.bind_eq_bind,Option.bind_some,parked] at shown
  cases Option.some.inj shown
  apply ArgRow.inactive
  change argsInactive call.entry.returnPoint.rip.toNat
  rw [pc]; decide +kernel

theorem ArgRows.of_live {s tid} (row : ArgRow s tid (Extra.ChildTrack.live s))
    (owner : KernelData.UserExecution s.external tid) : ArgRows s tid := by
  intro r shown
  cases Option.some.inj ((resume_live owner).symm.trans shown)
  exact row

theorem ArgvSlots.write_next {s u : KernelState} {tid} (j : Fin 13) (old : ArgvSlots s tid j.val)
    (store : u.external = memStore s.external (BitVec.ofNat 64 (slotAddress j)) (BitVec.ofNat 64 (slotValue j)))
    (written : taskBytes u tid (slotAddress j) (leBytes 8 (slotValue j))) : ArgvSlots u tid (j.val+1) := by
  intro k bound
  by_cases previous : k.val < j.val
  · intro i hi
    apply Eq.trans _ (old k previous i hi)
    apply taskByte_word_apart _ store
    intro b
    have apart : ∀ j k : Fin 13, k.val < j.val → ∀ a b : Fin 8,
        (slotAddress k + a.val) % BackingStore.pageSize ≠
          ((BitVec.ofNat 64 (slotAddress j) + BitVec.ofNat 64 b.val).toNat % BackingStore.pageSize) := by decide +kernel
    exact Ne.symm (apart j k previous ⟨i,by simpa [leBytes] using hi⟩ b)
  · have eq : k = j := Fin.ext (by omega)
    exact eq ▸ written

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
