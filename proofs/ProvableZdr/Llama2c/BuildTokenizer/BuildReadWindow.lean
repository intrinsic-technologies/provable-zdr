import ProvableZdr.Llama2c.ReadCheckpoint.StdioLayout

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio Llama2c.Calls
open Llama2c.ReadCheckpoint (StdioLayout)

/-- The main stack mapped at entry also supplies the foreign window at
    each builder subcall, including fread before malloc has returned again. -/
theorem mainNestedWindow {outer d : Call} {E tp depth} (sp : d.rsp=outer.rsp-1056)
    (layout : StdioLayout E tp outer.rsp 32712 56) (win : Window d.mem outer.rsp 32712 56)
    (fit : 1056+depth≤32712) : StdioLayout E tp d.rsp depth 1112 ∧ Window d.mem d.rsp depth 1112 := by
  have low := win.low
  have high := win.high
  have at_ : d.rsp.toNat=outer.rsp.toNat-1056 := by rw [sp]; exact win.at_ (by decide : 1056≤32712)
  have base : d.rsp-BitVec.ofNat 64 depth=outer.rsp-BitVec.ofNat 64 (1056+depth) := by rw [sp,BitVec.ofNat_add]; bv_omega
  have within_ : InWindow outer.rsp 32712 56 (windowRange d.rsp depth 1112) :=
    ⟨1056+depth,fit,by change depth+1112≤(1056+depth)+56; omega,base⟩
  have sub := HeapHere.within win within_
  have foreign : FileHeap.Foreign E (d.rsp-BitVec.ofNat 64 depth) (depth+1112) := by
    obtain ⟨x,hx,left,right⟩ := layout.stackForeign
    exact ⟨x,hx,Nat.le_trans left sub.1,Nat.le_trans sub.2 right⟩
  have geo : StdioLayout E tp d.rsp depth 1112 := by
    refine ⟨layout.codeEq,layout.text,layout.rodata,layout.dataSeg,layout.tpEq,foreign,?_⟩
    rw [at_,Nat.sub_sub]
    exact Nat.le_trans layout.stackBase (Nat.sub_le_sub_left fit _)
  refine ⟨geo,?_⟩
  rw [sp]; exact (win.lower (by decide : 1056≤32712)).shrink (by omega) (by decide)

end ProvableZdr.Llama2c.BuildTokenizer.Build
