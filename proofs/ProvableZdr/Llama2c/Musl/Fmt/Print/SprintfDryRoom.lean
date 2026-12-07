import ProvableZdr.Llama2c.Musl.Fmt.Print.SprintfLive
import ProvableZdr.Llama2c.Musl.Stdio.VfprintfDry

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio

private def vfDryOffsets : List (Nat×Nat) :=
  [(800,8),(792,8),(784,8),(776,8),(768,8),(760,8),(416,8),(464,16),(496,8),(480,16),(440,16),(456,8),(392,8)]

private theorem vfDryRanges {c : Call} {B} (sp : c.rsp=B+808#64) :
    Vfprintf.dryWrites c=vfDryOffsets.map (fun z => (B+u64 z.1,z.2)) := by
  simp [Vfprintf.dryWrites,Vfprintf.sourceWrites,Vfprintf.typeWrites,Vfprintf.copy,Vfprintf.types,Vfprintf.base,
    Vfprintf.coreSlot,Vfprintf.spills,StackWords.ranges,StackWords.slot,vfDryOffsets,sp,u64,Scan.add_sub_lit,Scan.add_add_lit] <;> decide

/-- The dry-call return link starts at offset 392. Even the highest
register save ends below vfprintf's return link at 808. -/
theorem vfDryRange {c : Call} {B w} (sp : c.rsp=B+808#64) (hw : w∈Vfprintf.dryWrites c) :
    ∃ a : Nat, w.1=B+u64 a ∧ 392≤a ∧ a+w.2≤808 ∧ 0<w.2 := by
  rw [vfDryRanges sp] at hw
  obtain ⟨z,mem,rfl⟩ := List.mem_map.mp hw
  have all_ : vfDryOffsets.all (fun z => decide (392≤z.1 ∧ z.1+z.2≤808 ∧ 0<z.2))=true := by decide
  exact ⟨z.1,rfl,of_decide_eq_true (List.all_eq_true.mp all_ _ mem)⟩

/-- The ABI saves lie below the return slot, and the supplied va_list starts at or above it. -/
theorem vfDryRoomAt {c : Call} {B} {off : Nat} (sp : c.rsp=B+808#64) (src : word c.args 2=B+u64 off)
    (above : 808≤off) (top : off+24≤1328)
    (fr : Region c.mem B 1328) (align_ : B.toNat%16=0) : Vfprintf.DryRoom c := by
  have base : Vfprintf.base c=B+400#64 := by unfold Vfprintf.base; rw [sp]; bv_omega
  have types : Vfprintf.types c=B+464#64 := by unfold Vfprintf.types; rw [base]; bv_omega
  have second : Vfprintf.base c+80=B+480#64 := by rw [base]; bv_omega
  have copy : Vfprintf.copy c=B+440#64 := by unfold Vfprintf.copy; rw [base]; bv_omega
  have front : Vfprintf.source c=B+u64 off := src
  have back : Vfprintf.source c+16=B+u64 (off+16) := by rw [front]; unfold u64; rw [BitVec.ofNat_add]; bv_omega
  refine ⟨regionSlots (off:=808) fr sp (by decide) (by decide),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [types,show (B+464#64).toNat=B.toNat+464 from toNat_add_ofNat fr.low (show 464<1328 by decide)]; omega
  · rw [second,show (B+480#64).toNat=B.toNat+480 from toNat_add_ofNat fr.low (show 480<1328 by decide)]; omega
  · rw [types]; exact fr.writeAt 464 16 (by decide) (by decide)
  · rw [second]; exact fr.writeAt 480 16 (by decide) (by decide)
  · rw [copy]; exact fr.writeAt 440 16 (by decide) (by decide)
  · rw [front]; exact fr.readAt off 16 (by omega) (by decide)
  · rw [back]; exact fr.readAt (off+16) 8 (by omega) (by decide)
  · intro w hw
    obtain ⟨a,addr,_,hi,nz⟩ := vfDryRange sp (List.mem_append_left _ hw)
    rw [back,front,addr]
    exact ⟨fr.apartAt off 16 a w.2 (by omega) (by omega) (by decide) nz (.inr (by omega)),
      fr.apartAt (off+16) 8 a w.2 (by omega) (by omega) (by decide) nz (.inr (by omega))⟩
  · rw [back,copy]; exact fr.apartAt (off+16) 8 440 16 (by omega) (by decide) (by decide) (by decide) (.inr (by omega))

theorem vfDryRoom {c : Call} {B} (sp : c.rsp=B+808#64) (src : word c.args 2=B+1112#64)
    (fr : Region c.mem B 1328) (align_ : B.toNat%16=0) : Vfprintf.DryRoom c :=
  vfDryRoomAt (off:=1112) sp src (by decide) (by decide) fr align_

end ProvableZdr.Llama2c.Musl.Fmt.Print
