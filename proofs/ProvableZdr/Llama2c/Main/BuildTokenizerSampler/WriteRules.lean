import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Interior

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

private theorem filesOfWrites {origin} (s : KernelState) (ws : List Write)
    (files : Files origin s.external)
    (allowed : ∀ w ∈ ws, ∀ a len, w.component = .mem a len → Writable Img.code s.external a len) :
    Files origin (applyWrites s ws).external := by
  induction ws generalizing s with
  | nil => exact files
  | cons w tail ih =>
    rw [applyWrites_cons]
    have rest := fun v hv => allowed v (List.mem_cons_of_mem w hv)
    by_cases noMem : w.component.isMem = false
    · have eq := Write.apply_external s w noMem
      exact ih _ (eq ▸ files) (eq ▸ rest)
    · rcases w with @⟨n,dst,value⟩
      cases dst <;> try exact False.elim (noMem rfl)
      rename_i a
      have wr := allowed _ List.mem_cons_self a (n/8) rfl
      apply ih _ (files.store wr)
      intro v hv b len at_
      exact (writable_memStore_iff value).mpr (rest v hv b len at_)

private theorem filesOfTarget {origin} {e : KernelState → Effect} (s : KernelState) {a len}
    (single : (e s).components.filter Component.isMem = [.mem a len])
    (write : Writable Img.code s.external a len) (files : Files origin s.external) :
    Files origin (applyWrites s (e s).writes).external := by
  apply filesOfWrites _ _ files
  intro w hw b n eq
  have member : Component.mem b n ∈ (e s).components :=
    eq ▸ Effect.mem_components.mpr (.inl ⟨w,hw,rfl⟩)
  have only := List.mem_filter.mpr (show .mem b n ∈ (e s).components ∧
      Component.isMem (.mem b n) = true from ⟨member,rfl⟩)
  rw [single] at only
  cases List.mem_singleton.mp only
  exact write

namespace OpKeeps

theorem noMemory {p pre e rs} (shape : ∀ t, (e t).components.filter Component.isMem = []) :
    OpKeeps (.exec p pre e rs) := by
  intro args m v k ev start files
  simp only [OpOn.eval] at ev
  split at ev
  · cases ev
    rw [external_noMem (noMem_of_filter (shape _)),Op.state_external_kernel]
    exact files
  · contradiction

private theorem targetAtState {origin p m len} {rs : List Reg} {args : Values Value rs.length}
    {addr : KernelState → BitVec 64} {e : KernelState → Effect}
    (shape : ∀ t, (e t).components.filter Component.isMem = [.mem (addr t) len])
    (write : Writable Img.code m (addr (Op.state p rs args m)) len) (files : Files origin m) :
    Files origin (applyWrites (Op.state p rs args m) (e (Op.state p rs args m)).writes).external :=
  filesOfTarget _ (shape _) (by rwa [Op.state_external_kernel]) (by rwa [Op.state_external_kernel])

theorem store {p addr len e rs}
    (shape : ∀ t, (e t).components.filter Component.isMem = [.mem (addr t) len]) :
    OpKeeps (.exec p (ForAllInputs (DataStorePre p addr len)) e rs) := by
  intro args m v k ev start files
  rw [exec_store_kernel shape] at ev
  split at ev
  · rename_i h
    cases ev
    exact targetAtState shape h files
  · contradiction

theorem rmw {p addr len e rs}
    (shape : ∀ t, (e t).components.filter Component.isMem = [.mem (addr t) len]) :
    OpKeeps (.exec p (ForAllInputs (DataRmwPre p addr len)) e rs) := by
  intro args m v k ev start files
  rw [exec_rmw_kernel shape] at ev
  split at ev
  · rename_i h
    cases ev
    exact targetAtState shape h files
  · contradiction

theorem locked {p addr len e rs}
    (shape : ∀ t, (e t).components.filter Component.isMem = [.mem (addr t) len]) :
    OpKeeps (.exec p (ForAllInputs (DataLockedRmwPre p addr len)) e rs) := by
  intro args m v k ev start files
  rw [exec_lockedRmw_kernel shape] at ev
  split at ev
  · rename_i h
    cases ev
    exact targetAtState shape h.1 files
  · contradiction

theorem aligned {p addr len align e rs}
    (shape : ∀ t, (e t).components.filter Component.isMem = [.mem (addr t) len]) :
    OpKeeps (.exec p (ForAllInputs (DataAlignedStorePre p addr len align)) e rs) := by
  intro args m v k ev start files
  rw [exec_alignedStore_kernel shape] at ev
  split at ev
  · rename_i h
    cases ev
    exact targetAtState shape h.1 files
  · contradiction

theorem push {p rip val rs} : OpKeeps (.exec p (ForAllInputs (DataPushPre p))
    (pushEffect rip val) rs) := by
  intro args m v k ev start files
  rw [exec_push_kernel] at ev
  split at ev <;> cases ev
  exact files.store (by assumption)

theorem movs {p n L rs} : OpKeeps (.exec p (ForAllInputs (DataMovsPre p (n/8)))
    (movsEffect n p L) rs) := by
  intro args m v k ev start files
  rw [exec_movs_kernel rfl] at ev
  split at ev
  · rename_i h
    cases ev
    exact files.store h.2.2
  · contradiction

theorem repMovs {p n L rs} : OpKeeps (.exec p (ForAllInputs (RepMovsStepPre p (n/8)))
    (repMovsStepEffect n p L) rs) := by
  intro args m v k ev start files
  rw [exec_repMovs_kernel rfl] at ev
  split at ev
  · rename_i h
    cases ev
    split
    · exact files
    · rename_i more
      exact files.store ((h.resolve_left more).2.2)
  · contradiction

theorem repStos {p n L rs} : OpKeeps (.exec p (ForAllInputs (RepStosStepPre p (n/8)))
    (repStosStepEffect n p L) rs) := by
  intro args m v k ev start files
  rw [exec_repStos_kernel rfl] at ev
  split at ev
  · rename_i h
    cases ev
    split
    · exact files
    · rename_i more
      exact files.store ((h.resolve_left more).2)
  · contradiction

end OpKeeps
end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
