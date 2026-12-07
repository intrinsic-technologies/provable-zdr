import Hkdf.Proofs.ExpandFromPrk.BodyFrame
import Hkdf.Proofs.NewExpand.ArrayCalls
import Hkdf.Proofs.Common.Inputs

namespace Hkdf.Proofs.ExpandFromPrk

open Hkdf.Spec.Program Hkdf.Proofs.Program Hkdf.Proofs.Common Hkdf.Proofs.Common.Machine
open Hkdf.Proofs.Common.CallFrame
open Hkdf.Proofs.NewExpand (BodyPre SlicePre ArrayPre)
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

/-- All arguments at the inner expand call and its initialized HMAC value. -/
structure ReadyBody [Bindings] (initial s : RamState) (prk : ByteArray) : Prop extends BodyEntry initial s where
  rip : s.RIP = 0x2000f250
  context : s.regValue .rdi = stackPtr initial - 192
  table : s.regValue .rsi = initial.regValue .rdx
  count : s.regValue .rdx = initial.regValue .rcx
  length : s.regValue .r8 = initial.regValue .r9
  hmac : HmacAt s (s.regValue .rdi) prk ByteArray.empty

abbrev bodyLayout : StackCallLayout hkdfSha256ExpandMinStackBytes 0 144 2264 :=
  ⟨384,0,192,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem bodyPre [bindings : Bindings] {initial s : RamState} {prk : ByteArray}
    {info : Array Input} {length : Nat}
    (call : ValidExpandCall Extracted.hkdfSha256ExpandAddress hkdfSha256ExpandMinStackBytes initial prk info length)
    (enough : 32 ≤ prk.size) (stride : UnitStringStride bindings)
    (outside : ¬ InProgram (returnBoundary initial).rip) (core : ReadyBody initial s prk) :
    BodyPre s (returnBoundary initial) prk length := by
  have stack := call.stack
  have low : 2648 ≤ (stackPtr initial).toNat := stack.2.2.1
  have high := (stack_bounds stack).2
  have within := stack_layout_within stack bodyLayout core.rsp core.context
  have keyWithin := within (registerRegion s .rdi 144) (by simp)
  have stackWithin := within (Stack.region s 2264) (by simp)
  have bounds := stack_layout_bounds stack bodyLayout core.rsp core.context
  have keyStart : (registerRegion s .rdi 144).start = (stackPtr initial).toNat - 192 := bounds.1
  have endStack : (Stack.region s 2264).start + (Stack.region s 2264).size =
      (stackPtr initial).toNat - 384 + 8 := bounds.2.2
  have subSP : (stackPtr s).toNat = (stackPtr initial).toNat - 384 := by
    rw [core.rsp]
    exact stack_sub_toNat stack (show 384 ≤ 2648 by decide)
  have keyStack : (registerRegion s .rdi 144).Disjoint (Stack.region s 2264) := by
    intro a member inStack
    have lo := member.1
    have hi := inStack.2
    change (registerRegion s .rdi 144).start ≤ a at lo
    change a < (Stack.region s 2264).start + (Stack.region s 2264).size at hi
    omega
  have stackAvoid := (call.stackSeparation.2 _ (Vector.mem_singleton_self _)).2
  have avoid : (Stack.region s 2264).Avoids (fun a => InProgram a ∨ InPageTables a) :=
    fun a ha => stackAvoid a (stackWithin _ ha)
  have alloc (r : MemoryRegion) (member : r ∈ #v[registerRegion s .rdi 144, Stack.region s 2264]) :
      r.Allocated s.external := fun a ha =>
    Option.isSome_iff_exists.mp (core.run.allocated _ (Option.isSome_iff_exists.mpr
      (stack.2.1 _ (within r member a.toNat ha))))
  have keyBound : (registerRegion s .rdi 144).Bounded := by
    change (registerRegion s .rdi 144).start + 144 < 2^32
    omega
  have nested : Stack.Valid s 2264 := by
    refine ⟨?_, alloc _ (by simp), ?_, ?_⟩
    · change (Stack.region s 2264).start + (Stack.region s 2264).size < 2^32
      omega
    · change 2264 ≤ (stackPtr s).toNat
      omega
    · change (stackPtr s).toNat % 16 = 8
      have align : (stackPtr initial).toNat % 16 = 8 := stack.2.2.2
      omega
  have out (k : Nat) : registerRegion s .rcx k = expandOutputRegion initial k := by
    change (⟨(s.regValue .rcx).toNat,k⟩ : MemoryRegion) = ⟨(initial.regValue .r8).toNat,k⟩
    rw [core.output]
  have nestedCall : Hkdf.Proofs.Common.Machine.CallPre s (returnBoundary initial) 0x2000f250
      #v[registerRegion s .rdi 144] #v[] 2264 := {
    stride := stride, machine := core.run.machine, directionFlag := core.run.directionFlag,
    loaded := core.run.loaded, rip := core.rip,
    readsBounded := fun r hr => (Vector.mem_singleton.mp hr) ▸ keyBound,
    readsAllocated := fun r hr => (Vector.mem_singleton.mp hr) ▸ alloc _ (by simp),
    writesBounded := by simp, writesAllocated := by simp, stack := nested,
    writesDisjoint := by simp [MemoryRegion.PairwiseDisjoint], writesStackDisjoint := fun i => Fin.elim0 i,
    writesAvoid := by simp, stackAvoid := avoid, outerBoundary := outside,
    returnInProgram := by rw [core.boundary]; exact inProgram_of_textOffset 0x1401 (by decide) }
  refine ⟨nestedCall, enough, core.hmac, core.length ▸ call.outputLengthArgumentMatchesLength, ?_, ?_, ?_⟩
  · refine ⟨by simp [MemoryRegion.PairwiseDisjoint], ?_⟩
    intro r hr
    obtain rfl := Vector.mem_singleton.mp hr
    exact ⟨fun x hx => (List.mem_singleton.mp hx) ▸ keyStack, avoid⟩
  · intro pos lim
    rw [out]
    obtain ⟨b,mem⟩ := call.outputInMemoryIfWritten enough pos lim
    exact ⟨b, fun a ha => Option.isSome_iff_exists.mp (core.run.allocated a (Option.isSome_iff_exists.mpr (mem a ha)))⟩
  · intro pos lim
    rw [out]
    have sep := call.separationIfWritten enough pos lim
    have disjoint : (expandOutputRegion initial length).Disjoint (Stack.region initial hkdfSha256ExpandMinStackBytes) :=
      sep.1 0 1 (by decide)
    refine ⟨?_, ?_⟩
    · intro i j lt
      have hi := i.isLt
      have hj := j.isLt
      obtain ⟨rfl,rfl⟩ : i = 0 ∧ j = 1 := by
        constructor <;> apply Fin.ext <;> change _ = _ <;> omega
      exact fun a ha hb => disjoint a ha (stackWithin a hb)
    · intro r hr
      rcases (show r = expandOutputRegion initial length ∨ r = Stack.region s 2264 by simpa using hr) with rfl | rfl
      · exact ⟨fun x hx => (List.mem_singleton.mp hx) ▸ (fun a ha hb => disjoint a hb (keyWithin a ha)),
          (sep.2 _ (by simp)).2⟩
      · exact ⟨fun x hx => (List.mem_singleton.mp hx) ▸ keyStack, avoid⟩

end Hkdf.Proofs.ExpandFromPrk
