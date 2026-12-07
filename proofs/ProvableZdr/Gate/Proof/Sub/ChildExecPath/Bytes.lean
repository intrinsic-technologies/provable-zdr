import ProvableZdr.Gate.Proof.Sub.ChildExecPath.Fork
import ProvableZdr.Gate.Proof.Machine.Extra.ChildStore
import ProvableZdr.Gate.Proof.Machine.Extra.ChildNetwork
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Schedule

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs Extra Extra.ChildTrack

/-- The child's two pointer words and the eight literal bytes, indexed by its
actual TID and readable through its address space even while it is parked. -/
def ChildBytes (s : KernelState) (tid : Tid) : Prop :=
  taskBytes s tid 0x447a98 (leBytes 8 0x44e008) ∧ taskBytes s tid 0x44e018 (leBytes 8 pathAddress) ∧
    taskBytes s tid pathAddress (pathBytes ++ [0])

theorem childBytes_at_fork {h s w u es answers tid args} (spill : ForkWord 0x447a98 0x44e008)
    (config : ForkWord 0x44e018 pathAddress) (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 57)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some ⟨pid1,57,args,some (Int.ofNat tid.val)⟩)
    (above : 1 < tid.val) : ChildBytes u tid := by
  have pointers := fork_pointers spill config inv src call nr step seen above
  exact ⟨pointers.1,pointers.2,fork_literal inv src step seen above⟩

theorem ChildBytes.of_reads {s u tid} (old : ChildBytes s tid)
    (read : ∀ a ∈ ([0x447a98,0x44e018,pathAddress] : List Nat), ∀ j : Fin 8,
      taskByte u tid (a+j.val) = taskByte s tid (a+j.val)) : ChildBytes u tid := by
  refine ⟨fun i hi => (read _ (by decide) ⟨i,hi⟩).trans (old.1 i hi),
    fun i hi => (read _ (by decide) ⟨i,hi⟩).trans (old.2.1 i hi),
    fun i hi => (read _ (by decide) ⟨i,hi⟩).trans (old.2.2 i hi)⟩

theorem ChildBytes.same {s u : KernelState} {tid} (old : ChildBytes s tid)
    (equal : u.external = s.external) : ChildBytes u tid :=
  old.of_reads (fun _ _ _ => by simp only [taskByte,equal])

/-- The flag store and the measured CALL, argv and rlimit stores have page
offsets disjoint from every byte in the two words and pathname. -/
def StoreApart (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i : Fin n, ∀ slot ∈ ([0x447a98,0x44e018,pathAddress] : List Nat), ∀ j : Fin 8,
    (a + BitVec.ofNat 64 i.val).toNat % BackingStore.pageSize ≠ (slot+j.val) % BackingStore.pageSize

/-- Two virtual addresses with different page offsets cannot name the same stored byte. -/
theorem taskByte_word_apart {s u : KernelState} {tid a b} {n : Nat} (v : BitVec n)
    (store : u.external = memStore s.external a v)
    (apart : ∀ i : Fin (n/8), (a + BitVec.ofNat 64 i.val).toNat % BackingStore.pageSize ≠
      b % BackingStore.pageSize) : taskByte u tid b = taskByte s tid b := by
  let put (k : KernelData) (i : Nat) := X86.Machine.PhysicalMemory.write k (a + BitVec.ofNat 64 i) (UInt8.ofNat (v.toNat >>> (8*i)))
  have fold (xs : List Nat) (base : KernelState) (bound : ∀ i ∈ xs, i < n/8) :
      taskByte {base with external := xs.foldl put base.external} tid b = taskByte base tid b := by
    induction xs generalizing base with
    | nil => rfl
    | cons i xs ih =>
      let next := {base with external := put base.external i}
      have same : taskByte next tid b = taskByte base tid b :=
        taskByte_store_apart rfl (apart ⟨i,bound _ List.mem_cons_self⟩)
      exact (ih next (fun k hk => bound _ (List.mem_cons_of_mem _ hk))).trans same
  have full := fold (List.range (n/8)) s (fun _ => List.mem_range.mp)
  simpa only [taskByte,store,memStore,put] using full

theorem ChildBytes.store {s u : KernelState} {tid a} {n : Nat} (old : ChildBytes s tid)
    (v : BitVec n) (store : u.external = memStore s.external a v) (apart : StoreApart a (n/8)) : ChildBytes u tid :=
  old.of_reads fun slot listed j => taskByte_word_apart v store (fun i => apart i slot listed j)

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
