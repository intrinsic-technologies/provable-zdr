import Hkdf.Proofs.ExpandFromPrk.BodyPre

namespace Hkdf.Proofs.ExpandFromPrk

open Hkdf.Spec.Program Hkdf.Proofs.Program Hkdf.Proofs.Common Hkdf.Proofs.Common.Machine
open Hkdf.Proofs.Common.CallFrame
open Hkdf.Proofs.NewExpand (BodyPre SlicePre ArrayPre)
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

private theorem descriptor_allocated {s : RamState} {a : Nat} {p n : BitVec 64}
    (first : (⟨a,8⟩ : MemoryRegion).Word64At s.external p)
    (second : (⟨a+8,8⟩ : MemoryRegion).Word64At s.external n) :
    (⟨a,16⟩ : MemoryRegion).Allocated s.external := by
  intro addr member
  change a ≤ addr.toNat ∧ addr.toNat < a+16 at member
  apply Option.isSome_iff_exists.mp
  by_cases lo : addr.toNat < a + 8
  · have eq : a + (addr.toNat-a) = addr.toNat := by omega
    have found := Memory.loadBytes_allocated first.2 (addr.toNat-a) (by omega)
    simpa only [← BitVec.ofNat_add, eq, BitVec.ofNat_toNat, BitVec.setWidth_eq] using found
  · have eq : a+8 + (addr.toNat-(a+8)) = addr.toNat := by omega
    have found := Memory.loadBytes_allocated second.2 (addr.toNat-(a+8)) (by omega)
    simpa only [← BitVec.ofNat_add, eq, BitVec.ofNat_toNat, BitVec.setWidth_eq] using found

/-- Pass every public info slice through the wrapper stack to the expansion body.
The table is dereferenced only on the positive, legal output-length branch. -/
theorem bodyArrayPre [bindings : Bindings] {initial s : RamState} {prk : ByteArray}
    {info : Array Input} {length : Nat}
    (call : ValidExpandCall Extracted.hkdfSha256ExpandAddress hkdfSha256ExpandMinStackBytes initial prk info length)
    (enough : 32 ≤ prk.size) (stride : UnitStringStride bindings)
    (outside : ¬ InProgram (returnBoundary initial).rip) (core : ReadyBody initial s prk) :
    ArrayPre s (returnBoundary initial) prk info length := by
  have pre := bodyPre call enough stride outside core
  have tableEq : registerRegion s .rsi (16*info.size) = sliceTable initial info.size := by
    simp only [sliceTable, registerRegion, core.table]
  have outEq : registerRegion s .rcx length = expandOutputRegion initial length := by
    change (⟨(s.regValue .rcx).toNat,length⟩ : MemoryRegion) = ⟨(initial.regValue .r8).toNat,length⟩
    rw [core.output]
  have within := stack_layout_within call.stack bodyLayout core.rsp core.context
  have stackWithin := within (Stack.region s 2264) (by simp)
  refine ⟨pre, core.count ▸ call.countArgumentMatchesInputs, ?_, ?_⟩
  · intro pos lim nonempty
    rw [tableEq]
    exact (call.infoInMemoryIfWritten enough pos lim).1 nonempty
  intro pos lim i
  have hi := i.isLt
  have bound := (call.infoInMemoryIfWritten enough pos lim).1 (by omega)
  change (initial.regValue .rdx).toNat + 16*info.size < 2^32 at bound
  have addr : (s.regValue .rsi + BitVec.ofNat 64 (16*i.val)).toNat =
      (initial.regValue .rdx).toNat + 16*i.val := by
    rw [core.table, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have frame : MemoryWriteFrame initial s #v[expandOutputRegion initial length, Stack.region initial hkdfSha256ExpandMinStackBytes] := by
    apply frame_mono core.run.frame
    intro r hr a ha
    obtain rfl := Vector.mem_singleton.mp hr
    exact ⟨_, by simp, ha⟩
  obtain ⟨first, second, bytes⟩ := expand_descriptor_of_frame call enough pos lim frame i
  let a := (s.regValue .rsi + BitVec.ofNat 64 (16*i.val)).toNat
  have ptr : (⟨a,8⟩ : MemoryRegion).Word64At s.external info[i].address := by
    have eq : 16*i.val = 8*(2*i.val) := by omega
    simpa only [a, addr, eq, tableEntry, sliceTable, registerRegion] using first
  have len : (⟨a+8,8⟩ : MemoryRegion).Word64At s.external (BitVec.ofNat 64 info[i].bytes.size) := by
    have eq : (initial.regValue .rdx).toNat + 8*(2*i.val+1) =
        (initial.regValue .rdx).toNat + 16*i.val + 8 := by omega
    simpa only [a, addr, tableEntry, sliceTable, registerRegion, eq] using second
  have descrBound : (⟨a,16⟩ : MemoryRegion).Bounded := by
    change a+16 < 2^32
    dsimp only [a]
    rw [addr]
    omega
  have inputBound := bytes.1
  change info[i].address.toNat + info[i].bytes.size < 2^32 at inputBound
  refine ⟨pre, descrBound, descriptor_allocated ptr len, ptr, len, by omega, fun _ _ => bytes, ?_⟩
  intro _ _
  have sep := call.separationIfWritten enough pos lim
  have roots := pre.separation pos lim
  refine ⟨roots.1, ?_⟩
  intro w hw
  refine ⟨?_, (roots.2 w hw).2⟩
  have mapWrite : ∃ r ∈ #v[expandOutputRegion initial length, Stack.region initial hkdfSha256ExpandMinStackBytes],
      ∀ x, w.Contains x → r.Contains x := by
    rcases (show w = registerRegion s .rcx length ∨ w = Stack.region s 2264 by simpa using hw) with rfl | rfl
    · exact ⟨_, by simp, fun _ h => outEq ▸ h⟩
    · exact ⟨_, by simp, stackWithin⟩
  obtain ⟨r,hr,sub⟩ := mapWrite
  intro read hread x hx hwx
  rcases (show read = (⟨a,16⟩ : MemoryRegion) ∨ read = info[i].region by simpa only [a, Input.region, List.mem_cons, List.not_mem_nil, or_false] using hread) with rfl | rfl
  · apply (sep.2 r hr).1 (sliceTable initial info.size) (by simp) x _ (sub x hwx)
    change a ≤ x ∧ x < a+16 at hx
    change (initial.regValue .rdx).toNat ≤ x ∧ x < (initial.regValue .rdx).toNat + 16*info.size
    dsimp only [a] at hx
    rw [addr] at hx
    omega
  · apply (sep.2 r hr).1 info[i].region _ x hx (sub x hwx)
    apply List.mem_cons_of_mem
    exact List.mem_iff_getElem.mpr ⟨i.val, by simp, by simp⟩

end Hkdf.Proofs.ExpandFromPrk
