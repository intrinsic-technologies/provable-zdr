import LinuxUserProofs.Musl.WrapperCompose
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.PointerRead
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.StringRead

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Extra Extra.ChildTrack

abbrev argumentAddresses := List.ofFn argAddress
private theorem ArgumentLiterals.readable {s tid} (old : ArgumentLiterals s tid)
    (call : KernelData.PendingSyscall s.external tid) (a : Nat)
    (lo : 0x4070d8 ≤ a) (hi : a + 8 ≤ 0x407138) : VM.AccessOk s.external .read a 8 := by
  have rep : (BitVec.ofNat 64 a).toNat = a := Nat.mod_eq_of_lt (by omega)
  rw [← rep]
  apply (privconst% LinuxUserProofs.Musl.WrapperCompose LinuxUserProofs.Musl.accessOk_of_readable)
    (p := BitVec.ofNat 64 a)
  refine ⟨by rw [rep]; unfold LinuxUserProofs.Memory.userLimit; omega,?_⟩
  intro i small
  let off : Fin 0x60 := ⟨a+i-0x4070d8,by omega⟩
  have read := old off
  rw [show 0x4070d8 + off.val = a+i by dsimp [off]; omega] at read
  rw [rep]
  exact (current_byte call.selected read).2.1

/-- The concrete pointer array, empty environment, and argument bytes as read
by the native kernel of the pending gate call. -/
structure NativeVectors (k : KernelData) (sp : AddressSpace) : Prop where
  pointer : ∀ j : Fin 13, PointerWord k sp (slotAddress j) (slotValue j)
  empty : PointerWord k sp 0x4070d8 0
  string : ∀ j : Fin 12, ShortString k sp (argAddress j) (argText j)
  path : ShortString k sp pathAddress pathBytes

theorem PathState.nativeVectors {s tid} (old : PathState s tid) (mi : MachineInv s) (other : tid ≠ pid1)
    (call : KernelData.PendingSyscall s.external tid) (nr : Engine.syscallNumber call.entry.context = 59) :
    ∃ sp, NativeVectors s.external sp := by
  obtain ⟨sp,_,_,space,_⟩ := (old.storage.memory _ (TaskAt.lookup call.toTaskAt)).2 0x447bb0 (by decide)
  have vectors := old.vectors mi other call nr
  have literal := vectors.literals
  have buffer {a bs} (lo : a+bs.length ≤ 0x448000) (bytes : taskBytes s tid a bs) : KernelBuffer s.external sp a bs :=
    KernelBuffer.of_task mi other call space (Nat.le_trans lo (by decide)) (Nat.le_trans lo (by decide)) bytes
  have short {a xs} (lo : 0x4070d8 ≤ a) (hi : a+8 ≤ 0x407138)
      (len : xs.length < 8) (clean : 0 ∉ xs) (bytes : taskBytes s tid a (xs++[0])) : ShortString s.external sp a xs := by
    exact ⟨buffer (by simp; omega) bytes,clean,len,literal.readable call a lo hi⟩
  refine ⟨sp,⟨?_,⟨buffer (by decide) literal.environment,by decide⟩,?_,?_⟩⟩
  · intro j
    exact ⟨buffer ((by decide +kernel : ∀ j : Fin 13, slotAddress j+(leBytes 8 (slotValue j)).length ≤ 0x448000) j)
      (vectors.words j j.isLt),(by decide +kernel : ∀ k : Fin 13, littleEndian (leBytes 8 (slotValue k)) = slotValue k) j⟩
  · intro j
    obtain ⟨lo,hi,len,clean⟩ := (by decide +kernel : ∀ i : Fin 12, 0x4070d8 ≤ argAddress i ∧ argAddress i+8 ≤ 0x407138 ∧
      (argText i).length < 8 ∧ 0 ∉ argText i) j
    exact short lo hi len clean (literal.string j)
  · exact short (by decide) (by decide) (by decide) (by decide) (old.saved mi other call nr).1

private theorem pointers_nonzero {a : Nat} (nz : a ≠ 0) : pointers a = pointerLoop (Loader.maxArgStrings+1) a [] := by
  unfold pointers
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent
    (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.pointers))))
  simp only [beq_iff_eq,ite_eq_right nz]

theorem NativeVectors.argv_read {k sp} (rows : NativeVectors k sp) (c : Context) (kernel : c.kernel = k) :
    ((pointers argvBase).run).run c = .ok (.ok argumentAddresses.reverse,c) := by
  rw [pointers_nonzero (by decide : argvBase ≠ 0)]
  have read := read_pointer_vector c kernel argumentAddresses argvBase (Loader.maxArgStrings+1) []
    (by decide +kernel) (by
      intro j
      let i : Fin 13 := ⟨j.val,by simpa [argumentAddresses] using j.isLt⟩
      have eq : (argumentAddresses++[0])[j.val]'(by simpa using j.isLt) = slotValue i :=
        (by decide +kernel : ∀ x : Fin 13, (argumentAddresses++[0])[x.val]'x.isLt = slotValue x) i
      rw [eq]; exact rows.pointer i)
    (by decide +kernel)
  simpa only [List.append_nil] using read

theorem NativeVectors.env_read {k sp} (rows : NativeVectors k sp) (c : Context) (kernel : c.kernel = k) :
    ((pointers 0x4070d8).run).run c = .ok (.ok [],c) := by
  rw [pointers_nonzero (by decide : (0x4070d8 : Nat) ≠ 0)]
  apply read_pointer_vector (sp := sp) c kernel [] 0x4070d8 (Loader.maxArgStrings+1) [] (by decide) _ (by simp)
  intro j
  have zero : j.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)
  simpa [zero] using rows.empty

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
