import ProvableZdr.Llama2c.Main.Startup.StaticTls
import ProvableZdr.Llama2c.Launch.Foreign.Segments

namespace ProvableZdr.Llama2c.Main.Startup
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl Mallocng
open LinuxUserPrelude (LoadedWith)
open Span

private def fieldChecked (f : Field) : Bool :=
  decide (f.width ≤ 8 ∧ f.addr.toNat+8 ≤ 0x419000) &&
    ((f.addr == needLocksAddr && f.width == 1) ||
      (libcWrites++tlsWrites).all (separate (.fixed f.addr.toNat 8)))

private theorem checked : (emptyHeap 0).fields.all fieldChecked = true := by decide +kernel

/-- Each empty-heap field retains its loader value at the particular main entry,
    including need_locks adjacent to the initialized TLS globals. -/
theorem MainInput.heapField {s c o rs d tid input launch}
    (load : LoadedWith Spec.P Img.elfBytes input launch s tid) (h : Input s c)
    (init : Initialized s c o rs) (main : MainInput s o d)
    {base : Nat} {f : Field} (field : f ∈ (emptyHeap base).fields) (before : f.Holds s.external) :
    f.Holds d.mem := by
  have ok := List.all_eq_true.mp checked f (show f ∈ (emptyHeap 0).fields from field)
  simp only [fieldChecked,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_append] at ok
  obtain ⟨⟨width,low⟩,flags|rest⟩ := ok
  all_goals refine ⟨⟨before.1.1,Accessible.of_space' (main.space h init) before.1.2⟩,Eq.trans ?_ before.2⟩
  · obtain ⟨a,w⟩ := flags
    rw [a,w]
    exact main.libcFlags load h init 2 (by decide)
  · have eq := main.staticWord h init f.addr low rest.1 rest.2
    have get (k : KernelData) := LinuxUserProofs.VM.extractLsb'_memLoad k f.addr (n:=64) 0 (8*f.width)
      (by decide) (by omega) (by omega)
    have slice := get d.mem
    rw [eq] at slice
    simpa using slice.symm.trans (get s.external)

/-- Main enters with the same empty mallocng heap, foreign ranges and page
    charge as at launch. The selected space supplies the actual program break. -/
theorem MainInput.heap {s c o rs d tid input launch}
    (load : LoadedWith Spec.P Img.elfBytes input launch s tid) (h : Input s c)
    (init : Initialized s c o rs) (main : MainInput s o d) (foreign : List Range)
    (mapped : RangesMapped s.external foreign) :
    HeapInv ⟨Img.code,foreign⟩ d.mem (emptyHeap (spaceDataPages (Memory.space s.external))) := by
  let E : HeapEnv := ⟨Img.code,foreign⟩
  have inv := (heapInv_atLaunch load E rfl mapped).1
  have sp := main.space h init
  have old := inv.2.1.ctxRW
  have entry : ∃ a, s.external.currentSpace? = some a := by
    obtain ⟨_,_,read,_,ok⟩ := load
    rw [load_ok_eq_build ok (elf_static read),Linux.build_currentSpace]; exact ⟨_,rfl⟩
  obtain ⟨initial,cur⟩ := entry
  exact ⟨inv.1,⟨fun f hf => main.heapField load h init hf (inv.2.1.fields _ hf),
    by simp [emptyHeap],⟨old.1.1,Accessible.of_space' sp old.1.2⟩,
    old.2.1,Accessible.of_space' sp old.2.2.1,fun x hx => Apart.of_space' sp (old.2.2.2 x hx)⟩,
    ⟨sp ▸ inv.2.2.budget,by simp [emptyHeap],by simp [emptyHeap],
    fun r hr => ⟨(mapped r hr).1,fun i hi => sp ▸ (mapped r hr).2 i hi⟩,fun a found => by
      have eq := sp
      simp only [Memory.space,found,cur,Option.getD_some] at eq
      exact eq ▸ inv.2.2.brk initial cur⟩⟩

end ProvableZdr.Llama2c.Main.Startup
