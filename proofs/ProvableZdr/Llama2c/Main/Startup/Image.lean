import ProvableZdr.Llama2c.Main.Startup.Enter
import ProvableZdr.Linux.LoaderState

namespace ProvableZdr.Llama2c.Main.Startup
open X86 X86Proofs LinuxUser LinuxUser.Loader LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl
open LinuxUserPrelude (LoadedWith)

/-- Calls made by musl can take every permitted kernel reply on the initial process. -/
theorem callsAtLaunch {s tid input launch} (h : LoadedWith Spec.P Img.elfBytes input launch s tid) :
    CallsReady s.external := by
  have kvm := noKvm_of_loadedWith h
  obtain ⟨p,ch,read,_,load⟩ := h
  refine ⟨(Quiet.of_load load).current,kvm,?_⟩
  rw [load_ok_eq_build load (ProvableZdr.Llama2c.elf_static read)]
  rintro t a ⟨task,process,sig,ht,hp,hd,hi,_⟩
  have only := build_only p input launch ch tid none t task ht
  subst only
  obtain ⟨_,found,_,_,procId,_⟩ := build_task p input launch ch t none
  rw [found] at ht; cases ht
  rw [procId] at hp
  unfold KernelData.process? at hp
  rw [Linux.build_processes,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert_self] at hp
  cases hp
  exact (Linux.afterExec_handler launch.keptLimits launch.inherited.ignoredSignals sig).elim hd hi

theorem callsAtEntry {s tid input launch c} (load : LoadedWith Spec.P Img.elfBytes input launch s tid)
    (h : Input s c) (b : BackingStore) : CallsReady {c.mem with backing:=b} := by
  obtain ⟨_,mem⟩ := h.memory.eq
  rw [mem]
  have r := callsAtLaunch load
  exact ⟨r.quiet,⟨r.kvm.files,r.kvm.vms⟩,r.noHandler⟩

/-- The loader zeros every word musl reads from libc.tls_head and main_tls.
    The word survives the pushes between the process entry and __init_libc. -/
theorem zeroAtEntry {s tid input launch c} (load : LoadedWith Spec.P Img.elfBytes input launch s tid)
    (h : Input s c) (a : BitVec 64) (lo : 0x417318≤a.toNat) (hi : a.toNat+8≤0x419000) :
    memLoad c.mem a 64=0 := by
  let data := Musl.Stdio.LaunchImage.dataAtLaunch load
  have read := (data.access a 8 (by omega) hi).1
  have inj := (Mallocng.rodataAtLaunch load).inj
  have sp := h.high
  have top := h.tables.range
  rw [h.memory.load_disj inj read.1 (fun w hw => by
    simp only [entryWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl <;> refine ⟨?_,Or.inl ?_⟩ <;> change _ ≤ _ <;> bv_omega)]
  apply memLoad_eq_of_memByte (by decide)
  intro i lt
  have sm : i<8 := lt
  have adr := toNat_add_ofNat read.1 sm
  have zero : memByte s.external (a+BitVec.ofNat 64 i)=0 := by
    by_cases inFile : a.toNat+i<0x418000
    · rw [data.byte _ (by omega) (by omega)]
      exact ite_eq_right_iff.2 fun b => absurd b (by omega)
    · exact Launch.Foreign.lastPageZero load _ (by omega) (by omega)
  rw [zero]; simp [storedByte]

theorem codeLow (x : BitVec 64 × UInt8) (hx : x∈Img.code) : x.1.toNat<Memory.userLimit := by
  have b := Argv.codeEnd hx
  unfold Memory.userLimit
  omega

end ProvableZdr.Llama2c.Main.Startup
