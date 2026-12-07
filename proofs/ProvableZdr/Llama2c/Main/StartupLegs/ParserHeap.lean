import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.HeapWrites
import ProvableZdr.Llama2c.Main.Argv.Geometry
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.MainLocals
import ProvableZdr.Llama2c.Main.StartupLegs.Launch

namespace ProvableZdr.Llama2c.Composition.Startup

set_option maxRecDepth 8192

open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Llama2c Mallocng ProvableZdr.Llama2c.Calls ProvableZdr.Llama2c.Main ProvableZdr.Llama2c.Main.BuildTokenizerSampler Musl.Stdio Concrete

private theorem belowRaw {raw : BitVec 64} {r : Range} (lo : 32768 ≤ raw.toNat)
    (left : raw.toNat - 32768 ≤ r.1.toNat) (right : r.1.toNat + r.2 ≤ raw.toNat) :
    InWindow raw 32768 0 r := by
  refine ⟨raw.toNat-r.1.toNat,by omega,by omega,?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [rsp_sub_toNat (by omega)]
  omega

private theorem inBounds {top rsp lo len : Nat} (base : rsp = top-56) (room : 32768 ≤ top)
    (left : rsp-9640 ≤ lo) (right : lo+len ≤ rsp) : top-32768 ≤ lo ∧ lo+len ≤ top := by omega

private theorem outsideBounds {top rsp lo hi : Nat} (base : rsp = top-56) (room : 32768 ≤ top)
    (apart : hi ≤ top-32768 ∨ top+0 ≤ lo) : hi ≤ rsp-32712 ∨ rsp+56 ≤ lo := by
  rw [base,Nat.sub_sub,Nat.sub_add_cancel (Nat.le_trans (by decide : 56 ≤ 32768) room)]
  exact apart

/-- The five parser iterations write only inside the original caller window.
    After the prologue the same window is based 56 bytes below the launch RSP. -/
theorem parsedHeapWindow {l : Launch} {H d ptr w m}
    (g : Argv.Geometry d (reg l.initial .rsp) ptr) (parsed : Argv.At d 5 w m)
    (sp : d.rsp = reg l.initial .rsp - 56)
    (h : HeapHere (heapEnv l) H 0x418078 [] d.mem (reg l.initial .rsp) 32768 0) :
    HeapHere (heapEnv l) H 0x418078 [] m d.rsp 32712 56 := by
  let raw := reg l.initial .rsp
  have low : 32768 ≤ raw.toNat := h.window.low
  have addr : d.rsp.toNat = raw.toNat - 56 := sp ▸ h.window.at_ (by decide : 56 ≤ 32768)
  have range := Argv.rangeBounds d (by have := g.lower; omega) (n:=5) (by decide)
  have inside (r : Range) (hr : r ∈ Argv.ranges d 5) : InWindow raw 32768 0 r := by
    obtain ⟨left,right⟩ := range r hr
    have both := inBounds addr low left right
    exact belowRaw low both.1 both.2
  have kept := h.kept parsed.writes.frame inside
  have same : windowRange d.rsp 32712 56 = windowRange raw 32768 0 := by
    refine Prod.ext ?_ rfl
    change d.rsp - 32712 = raw - 32768
    rw [sp]; change raw - 56 - 32712 = raw - 32768; bv_omega
  have outside : Outside d.rsp 32712 56 0x418078 8 := by
    obtain ⟨bound,apart⟩ := kept.tpOut
    refine ⟨bound,?_⟩
    change _ ≤ d.rsp.toNat-32712 ∨ d.rsp.toNat+56 ≤ _
    change _ ≤ raw.toNat-32768 ∨ raw.toNat+0 ≤ _ at apart
    exact outsideBounds addr low apart
  exact ⟨sp ▸ kept.window.lower (by decide : 56 ≤ 32768),kept.inv,kept.sys,kept.errno,
    outside,same ▸ kept.stackOff,kept.tpOff,kept.errnoOff,fun z => same ▸ kept.auxv z,
    kept.keepOff,kept.keepMapped⟩

/-- At the first heap the parser can protect its main frame, three strings,
    both prompt sentinels and musl's static FILE storage simultaneously. -/
theorem parsedHeap {l : Launch} {d : Call} {m : KernelData}
    (h : HeapHere (heapEnv l) (firstHeap l) 0x418078 [] m d.rsp 32712 56)
    (layout : Llama2c.ReadCheckpoint.StdioLayout (heapEnv l) 0x418078 d.rsp 32712 56)
    (space : Memory.space m = Memory.space l.initial.external)
    (mode : Mode.Inputs m (Argv.sp d) (memLoad m (Argv.sp d + 8) 64))
    (above : (Argv.sp d+968).toNat ≤ (memLoad m (Argv.sp d+8) 64).toNat) :
    HeapHere (heapEnv l) (firstHeap l) 0x418078 (samplerKeep m (Argv.sp d)) m d.rsp 32712 56 := by
  let B := Argv.sp d
  have base : B+968 = d.rsp := by unfold B Argv.sp; bv_omega
  rw [base] at above
  have low := layout.stackBase
  have data_ := Musl.Stdio.LaunchImage.dataAtLaunch (startupLaunch l).loaded
  have stat : ∀ r ∈ FileHeap.staticRanges, 0x416000 ≤ r.1.toNat ∧
      r.1.toNat + max 1 r.2 ≤ 0x419000 ∧ NumDisjoint r (ctxAddr,ctxSize) ∧
      NumDisjoint r (errnoAddr 0x418078,4) := by
    simp only [FileHeap.staticRanges,List.mem_cons,List.not_mem_nil,or_false,NumDisjoint]
    rintro r (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide +kernel
  have high (r : Range) (above_ : 0x419000 ≤ r.1.toNat) :
      NumDisjoint r (ctxAddr,ctxSize) ∧ NumDisjoint r (errnoAddr 0x418078,4) := by
    constructor <;> right
    · exact Nat.le_trans (by decide : ctxAddr.toNat + ctxSize ≤ 0x419000) above_
    · exact Nat.le_trans (by decide : (errnoAddr 0x418078).toNat + 4 ≤ 0x419000) above_
  have chatLen : Mode.Test.chat.bytes.length+1 = 5 := by decide +kernel
  have generateLen : Mode.Test.generate.bytes.length+1 = 9 := by decide +kernel
  change d.rsp.toNat ≤ (memLoad m (B+8) 64).toNat at above
  have ranges (r : Range) (member : r ∈ samplerKeep m B) :
      Readable m r.1 (max 1 r.2) ∧ NumDisjoint r (ctxAddr,ctxSize) ∧
        NumDisjoint r (errnoAddr 0x418078,4) := by
    simp only [samplerKeep,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with (((rfl|rfl|rfl|rfl)|(rfl|rfl))|old)
    · exact ⟨h.window.readAt (n:=976) (by decide : 968 ≤ 32712) (by decide),
        high _ (by change _ ≤ (d.rsp-968).toNat; bv_omega)⟩
    · exact ⟨chatLen ▸ mode.argument.2.1,high _ (by dsimp only; omega)⟩
    · exact ⟨generateLen ▸ (mode.literal .generate).2.1,by unfold NumDisjoint; decide +kernel⟩
    · exact ⟨chatLen ▸ (mode.literal .chat).2.1,by unfold NumDisjoint; decide +kernel⟩
    · have eq : B-1729 = d.rsp-BitVec.ofNat 64 2697 := by unfold B Argv.sp; bv_omega
      exact ⟨eq ▸ h.window.readAt (n:=1) (by decide : 2697 ≤ 32712) (by decide),
        high _ (by change _ ≤ (B-1729).toNat; rw [eq]; bv_omega)⟩
    · have eq : B-1217 = d.rsp-BitVec.ofNat 64 2185 := by unfold B Argv.sp; bv_omega
      exact ⟨eq ▸ h.window.readAt (n:=1) (by decide : 2185 ≤ 32712) (by decide),
        high _ (by change _ ≤ (B-1217).toNat; rw [eq]; bv_omega)⟩
    · obtain ⟨lo,hi,ctx,err⟩ := stat r old
      have rd := (data_.access _ _ lo hi).1
      exact ⟨⟨rd.1,Accessible.of_space space rd.2⟩,ctx,err⟩
  exact { h with
    keepOff := fun r hr => ⟨fun reg hr => (List.not_mem_nil hr).elim,(ranges r hr).2⟩
    keepMapped := fun r hr => (ranges r hr).1 }

end ProvableZdr.Llama2c.Composition.Startup
