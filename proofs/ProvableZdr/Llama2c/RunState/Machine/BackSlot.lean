import ProvableZdr.Llama2c.RunState.Machine.MainFrame
import ProvableZdr.Llama2c.RunState.Machine.ReturnFiles
import ProvableZdr.Llama2c.RunState.Machine.Transformer

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Mallocng Musl.Stdio Llama2c.Main Constructor

private theorem mem_record_old {ptr : Pointers} {fs : List Field} {old : List Range} {r : Range}
    (hr : r ∈ old) : r ∈ record ptr fs old := by
  induction fs generalizing old with
  | nil => exact hr
  | cons f fs ih =>
    change r ∈ record ptr fs (if ptr f = 0 then old else (ptr f, f.bytes) :: old)
    apply ih
    split
    · exact hr
    · exact List.mem_cons_of_mem _ hr

private theorem mem_record_field {ptr : Pointers} {fs : List Field} {old : List Range} {f : Field}
    (hf : f ∈ fs) (nz : ptr f ≠ 0) : (ptr f, f.bytes) ∈ record ptr fs old := by
  induction fs generalizing old with
  | nil => contradiction
  | cons hd xs ih =>
    rcases List.mem_cons.mp hf with rfl | tail
    · change (ptr f, f.bytes) ∈ record ptr xs (if ptr f = 0 then old else (ptr f, f.bytes) :: old)
      rw [ite_eq_right nz]
      exact mem_record_old List.mem_cons_self
    · exact ih tail

/-- The main-frame cells, returned pointers, and checkpoint descriptor all
    use the heap selected by the same sixteen physical field returns. -/
theorem backSlotAtField {l ds finish H J session t g} (cut : CutState l .state ds H)
    (entry : Entry (callerAt l (atPrefix l ds) H session))
    (mem : MemoryAt (callerAt l (atPrefix l ds) H session) J t.external)
    (order : g.map Grant.field = Field.all) (allocs : J.allocs = allocated H.allocs g)
    (installed : Installed t.external (word (callAt (atPrefix l ds)).args 7) (pointers g))
    (checked : Checked (pointers g))
    (closed : BuildTokenizerSampler.heapCallsClosed l finish)
    (frontBound : ∀ K ns k, Receipts l finish K ns k →
      K.dataPages ≤ (throughState.reverse.map Budget.need).sum)
    (stack : reg t .rsp = reg (atPrefix l ds) .rsp+8) (object : reg t .rbx=reg t .rsp+80)
    (steps : reg t .r12=512) (seed : reg t .r13=1) (opts : reg t .r14=0x3f66666600000000)
    (fs : word (argsOf (Machine.ThreadContext.capture t)) 53=0x418078)
    (df : (argsOf (Machine.ThreadContext.capture t))[22].get 1=0)
    (control : MxcsrDefault t) : BuildTokenizerSampler.TransformerBackSlot l finish J t := by
  let s := atPrefix l ds
  let base := reg s .rsp+8
  have slot : StateSlot l ds H s := cut.extra
  have keeps : BytesKept s.external t.external (retained s base) := fieldBytes entry mem
  have win := returnWindow cut mem keeps
  have save := StackWords.save_kept (callAt s) (savedWords (callAt s)) s.external
  have pipes := fieldPipes (appendKernelPath (KernelPath.stores (.refl s.external) save) mem.kernel)
  have locals := mainFrame (t:=t) slot.toMainLocalsMem keeps win pipes fs df
  have files := checkpointFilesAtField t cut entry mem
  have covered : (memLoad s.external (base+80+272) 64,7160352768) ∈ retained s base := by
    simp only [retained,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
    grind only
  have pages := keptRangeAtField mem covered
  have obj : reg t .rbx=base+80 := by rw [object,stack]
  have address : word (callAt s).args 7=base+80+136 := by
    obtain ⟨sp,_,dst⟩ := entryArgs cut.saved
    change word (callAt s).args 7=(callAt s).rsp+224 at dst
    change (callAt s).rsp=reg s .rsp at sp
    dsimp [base]; rw [dst,sp]; bv_omega
  rw [address] at installed
  have built := transformerAtReturn slot.weights keeps pages.read pages.off.1 obj files.modelFd installed
    mem.here.inv order allocs
  have head : (base,216) ∈ retained s base := List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  have tail : (base+344,632) ∈ retained s base :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have gsMem : ((0x417324 : BitVec 64), 4) ∈ retained s base :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have gsAfter : GsGlobal t.external :=
    GsGlobal.of_bytesKept slot.compute.gs keeps gsMem (keptRangeAtField mem gsMem).read
  have allBytes : BytesKept s.external t.external H.allocs :=
    ByteFrame.keptMono (mem.incoming entry) (fun _ hr => List.mem_append_right _ hr)
  have readWeights : Readable t.external (base+80+32) 104 := by
    have a : base+80+32 = (base+968)-856 := by bv_omega
    rw [a]; exact win.window.readAt (by decide : 856 ≤ 32712) (by decide : 104 ≤ 856 + 56)
  have mapEq : Llama2c.Main.Cleanup.modelBase t.external base = Llama2c.Main.Cleanup.modelBase s.external base := by
    unfold Llama2c.Main.Cleanup.modelBase
    have a : base+80+272 = base+344+BitVec.ofNat 64 8 := by bv_omega
    rw [a]; exact FileHeap.fieldKept keeps tail (by decide : 8 + 64 / 8 ≤ 632)
  have wc : WeightsCompute J t.external base :=
    slot.compute.afterFrame gsAfter mem.initialOwned allBytes readWeights mapEq (fun off fit => by
      have a : (base+80+32) + BitVec.ofNat 64 off = base + BitVec.ofNat 64 (112 + off) := by
        rw [BitVec.ofNat_add]; bv_omega
      rw [a]; exact FileHeap.fieldKept keeps head (by omega))
  have cfg : ConfigWordsAt t.external (base+80) := by
    have readCfg : Readable t.external (base+80) 28 := by
      have a : base+80 = (base+968)-888 := by bv_omega
      rw [a]; exact win.window.readAt (by decide : 888 ≤ 32712) (by decide : 28 ≤ 888 + 56)
    refine ⟨readCfg, fun off val listed => ?_⟩
    have fit : off + 4 ≤ 28 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
      rcases listed with h|h|h|h|h|h|h <;> omega
    have a : (base+80) + BitVec.ofNat 64 off = base + BitVec.ofNat 64 (80 + off) := by
      rw [BitVec.ofNat_add]; bv_omega
    have cfgAddr : reg s .rsp + 88 = base + 80 := by dsimp [base]; bv_omega
    have eq := FileHeap.fieldKept keeps head (off := 80 + off) (bits := 32) (by omega)
    change memLoad t.external (base + BitVec.ofNat 64 (80 + off)) 32 =
      memLoad s.external (base + BitVec.ofNat 64 (80 + off)) 32 at eq
    rw [a]
    exact eq.trans (a ▸ (cfgAddr ▸ slot.config.2 off val listed))
  have grants := recordGrants (old := H.allocs) (g := g) (order ▸ (by decide : Field.all.Nodup))
  rw [order] at grants
  have jAllocs : J.allocs = record (pointers g) Field.all H.allocs := allocs.trans grants
  have compute : TransformerCompute J t.external base := by
    refine ⟨wc, cfg, pointers g, installed, checked, fun f => ?_⟩
    by_cases z : pointers g f = 0
    · exact .inl z
    · exact .inr (jAllocs ▸ mem_record_field (by cases f <;> decide) z)
  refine ⟨?_,?_,closed,frontBound,?_,files.modelFd,files.freeFd,files.unmapped,files.zero,control,?_⟩
  · rw [stack]
    exact ⟨locals,steps,seed,opts,obj⟩
  · rw [stack]
    exact built
  · rw [stack]
    exact files.path
  · rw [stack]
    exact compute

end ProvableZdr.Llama2c.RunState.Machine
