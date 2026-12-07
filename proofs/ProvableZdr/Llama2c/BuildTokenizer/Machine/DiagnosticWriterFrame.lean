import ProvableZdr.Llama2c.BuildTokenizer.Machine.DiagnosticRanges
import ProvableZdr.Llama2c.Musl.Stdio.PipeWrite.DirectGeometry
import ProvableZdr.Llama2c.Musl.Stdio.PipeWrite.Stream

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio WriteRequest Llama2c.Calls Mallocng

/-- Transport the writer's loads through either kernel reply. The stack
bounds use its real RSP and the callback's three actual errno-path slots. -/
theorem writerLoadsOutside {c : Call} {sp : Ptr} {fd id tid before raw k resumed v o}
    (post : PipeWrite.Post c fd id tid before raw k resumed v o) (scratch : Scratch c)
    (inj : AllInjective c.mem) (bottom : 2216≤sp.toNat) (top : sp.toNat≤Memory.userLimit)
    (lo : sp.toNat-2216+144≤c.rsp.toNat) (hi : c.rsp.toNat+8≤sp.toNat)
    (file : WriteRequest.file c=stderr)
    (err : Musl.errnoSlot (prepared c) (word c.args 53)=0x4180ac) :
    ∀ a bits, a.toNat+bits/8≤Memory.userLimit →
      (∀ r∈diagnosticWrites sp, NumDisjoint (a,bits/8) r) → memLoad o.store a bits=memLoad c.mem a bits := by
  intro a bits bound off
  have base : (sp-2216).toNat=sp.toNat-2216 := rsp_sub_toNat bottom
  have stack := off (sp-2216,2216) (by simp [diagnosticWrites])
  have stackLoad {r : Range} (in_ : sp.toNat-2216≤r.1.toNat) (end_ : r.1.toNat+r.2≤sp.toNat) :
      Apart c.mem a (bits/8) r.1 r.2 := by
    apply inj.apart bound (by omega)
    change a.toNat+bits/8≤r.1.toNat ∨ r.1.toNat+r.2≤a.toNat
    change a.toNat+bits/8≤(sp-2216).toNat ∨ (sp-2216).toNat+2216≤a.toNat at stack
    omega
  have slot (j : Nat) (hj : j≤144) : Apart c.mem a (bits/8) (c.rsp-BitVec.ofNat 64 j) 8 := by
    apply stackLoad (r:=(c.rsp-BitVec.ofNat 64 j,8))
    all_goals dsimp only; rw [rsp_sub_toNat (by omega)]; omega
  apply (post.keeps scratch).2 a bits bound
  intro r hr
  rcases List.mem_append.mp hr with first|last
  · rcases List.mem_append.mp first with spills|errors
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp spills
      exact slot (8*i.1.val) (by have h := i.1.isLt; omega)
    · simp only [errnoRanges,List.mem_cons,List.not_mem_nil,or_false] at errors
      rcases errors with rfl|rfl|rfl|rfl
      · simpa [linkSlot,BitVec.sub_sub] using slot 112 (by decide)
      · simpa [linkSlot,BitVec.sub_sub] using slot 128 (by decide)
      · simpa [linkSlot,BitVec.sub_sub] using slot 144 (by decide)
      · dsimp only; rw [err]; exact inj.apart bound (by decide) (off _ (by simp [diagnosticWrites]))
  · obtain rfl := List.mem_singleton.mp last
    change Apart c.mem a (bits/8) (WriteRequest.file c) Musl.Stdio.fileBytes
    rw [file]; exact inj.apart bound (by decide) (off _ (by simp [diagnosticWrites]))

/-- None of the normalizer's stack words or its TLS errno word overlaps stderr. -/
theorem writerErrnoAway {c : Call} (inj : AllInjective c.mem) (top : c.rsp.toNat+8≤Memory.userLimit)
    (floor : 0x419000+144≤c.rsp.toNat) (file : WriteRequest.file c=stderr)
    (err : Musl.errnoSlot (prepared c) (word c.args 53)=0x4180ac) :
    ∀ r∈errnoRanges c, Apart c.mem (WriteRequest.file c) Musl.Stdio.fileBytes r.1 r.2 := by
  rw [file]
  have stack (j : Nat) (hj : j≤144) : Apart c.mem stderr Musl.Stdio.fileBytes (c.rsp-BitVec.ofNat 64 j) 8 := by
    apply inj.apart (by decide) (by rw [rsp_sub_toNat (by omega)]; omega)
    exact .inl (by change 0x417020+232≤_; rw [rsp_sub_toNat (by omega)]; omega)
  intro r hr
  simp only [errnoRanges,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl
  · simpa [linkSlot,BitVec.sub_sub] using stack 112 (by decide)
  · simpa [linkSlot,BitVec.sub_sub] using stack 128 (by decide)
  · simpa [linkSlot,BitVec.sub_sub] using stack 144 (by decide)
  · dsimp only; rw [err]; exact inj.apart (by decide) (by decide) (.inl (by decide))

end ProvableZdr.Llama2c.BuildTokenizer.Machine
