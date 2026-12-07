import ProvableZdr.Llama2c.Main.StartupLegs.Facts
import ProvableZdr.Llama2c.Main.StartupLegs.StackZero
import ProvableZdr.Llama2c.Main.Startup.StatusHeap
import ProvableZdr.Llama2c.Main.Startup.MainHandoff
import ProvableZdr.Llama2c.ReadCheckpoint.StdioLayout

/-! # The reached `__init_libc`/TLS heap frame at `main`, on the launch

`mainHeapHere` instantiates C's `Status.Resources.heapHere` at the heap environment and first
heap. Every `HeapHere` field except `sys` follows from `Input`, `Initialized` and `MainInput`.
`HeapSys d.mem` does not: `__init_tls`'s `CallsKeptApart` frame replaces the backing store with
only load equalities, so the allocator's kernel facts (`Allocated`, `CallsReady`) are carried
across the TLS calls by the physical path (`Status.Path.resources`) as `Status.Resources`.
`mainHeapHereOf` takes `HeapSys d.mem` directly. `mainStdioLayout` is geometry only. -/

namespace ProvableZdr.Llama2c.Composition.Concrete

open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Spec ProvableZdr.Spec.Llama2c Mallocng
open Llama2c ProvableZdr.Llama2c.Main ProvableZdr.Llama2c.Main.Startup
open LinuxUserPrelude (readExecutable)

theorem firstHeap_eq (l : Launch) :
    firstHeap l = emptyHeap (spaceDataPages (LinuxUserProofs.Memory.space l.initial.external)) := rfl

/-- The reached main's heap frame, given the allocator's kernel facts at main entry. -/
theorem mainHeapHereOf {l : Launch} {c o rs d} (h : Input l.initial c) (init : Initialized l.initial c o rs)
    (main : MainInput l.initial o d) (sys : HeapSys d.mem) :
    Llama2c.Calls.HeapHere (heapEnv l) (firstHeap l) 0x418078 [] d.mem (Boot.initialRsp l.initial) 32768 0 :=
  main.heapHere (startupLaunch l).loaded h init sys (heapEnv l).foreign (foreignMapped l)

/-- **The reached `__init_libc`/TLS heap frame at `main`.** `res` is the kernel resources the
    physical startup path carries to `__init_libc`'s return (`Status.Path.resources`). -/
theorem mainHeapHere {l : Launch} {c o rs d} (h : Input l.initial c) (init : Initialized l.initial c o rs)
    (main : MainInput l.initial o d) (res : Status.Resources l.initial.external o.store) :
    Llama2c.Calls.HeapHere (heapEnv l) (firstHeap l) 0x418078 [] d.mem (Boot.initialRsp l.initial) 32768 0 :=
  mainHeapHereOf h init main (res.main main).heap

/-- The stdio layout of main's frame: the ELF segments and the 32 KiB stack window below
    `initialRsp - 56` are foreign to the heap, and the window lies above the image. -/
theorem mainStdioLayout (l : Launch) :
    Llama2c.ReadCheckpoint.StdioLayout (heapEnv l) 0x418078 (Boot.initialRsp l.initial - 56) 32712 56 := by
  obtain ⟨read, possible, ok⟩ := l.ok.loaded.choose_spec.choose_spec
  obtain ⟨nat, bot, high, lt, top⟩ := stackGeometry (startupLaunch l) read possible ok
  have base : (Boot.initialRsp l.initial - 56 - BitVec.ofNat 64 32712).toNat =
      (Boot.initialRsp l.initial).toNat - 32768 := by
    have : 32768 ≤ (Boot.initialRsp l.initial).toNat := by omega
    bv_omega
  have sub : (Boot.initialRsp l.initial - 56).toNat = (Boot.initialRsp l.initial).toNat - 56 := by
    have : 56 ≤ (Boot.initialRsp l.initial).toNat := by omega
    bv_omega
  refine ⟨rfl, by simp [heapEnv], by simp [heapEnv], by simp [heapEnv], rfl, ?_, ?_⟩
  · refine ⟨_, by simp only [heapEnv, List.mem_cons, List.not_mem_nil, or_false]; right; right; right; right; right; rfl, ?_, ?_⟩
    · rw [base, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [base, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
  · rw [sub]
    omega

end ProvableZdr.Llama2c.Composition.Concrete
