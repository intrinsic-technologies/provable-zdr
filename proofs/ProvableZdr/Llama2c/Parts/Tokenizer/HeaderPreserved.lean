import ProvableZdr.Llama2c.BuildTokenizer.Machine.HeaderReadDischarged
import ProvableZdr.Llama2c.BuildTokenizer.Machine.LoopExtra

namespace ProvableZdr.Llama2c.Parts.Tokenizer

open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Llama2c.BuildTokenizer.Machine
open Prelude.Execution.CallingConvention (mxcsrControlBits)

open X86 X86Proofs.Lift X86Proofs.VM
open Llama2c.BuildTokenizer Llama2c.Main.BuildTokenizerSampler Llama2c.Main.Cleanup Musl.Stdio Img Llama2c.Calls

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

/-- Preservation at the successful block-10 header handoff. -/
theorem headerPreserved {l entry H₀ ds J x tables fp}
    (cut : CutState l .tokenizer entry H₀)
    (atEntry : At l .tokenizer (atPrefix l entry))
    (read : HeaderReadHandoff l entry H₀ ds J x tables fp) :
    (Memory.space x.machine.external).mappingAt? 0 = none ∧
    (∀ n, (fp, n) ∉ H₀.allocs) ∧
    StdioImageFacts l x.machine ∧
    mxcsrControlBits ((argsOf (Machine.ThreadContext.capture x.machine))[39].get 32) =
      mxcsrControlBits ((argsOf (Machine.ThreadContext.capture (atPrefix l entry)))[39].get 32) ∧
    (∀ r ∈ H₀.allocs, r ∈ J.allocs) ∧
    BytesKept (atPrefix l entry).external x.machine.external H₀.allocs ∧
    (Readable x.machine.external 0x417324 4 ∧ memLoad x.machine.external 0x417324 32 = 64) := by
  obtain ⟨start, x₀, v, k, w, out, rs, _, front, h, run, times, args, ready, post, _, last, mx⟩ := read
  let S := reg (atPrefix l entry) .rsp
  let root := S + 8 + 968
  let d := Build.readCtx .header v w k
  have active : AtThread l.tid x₀ (Build.block 8 Fn.build_tokenizer.b8 v x₀.machine.external entryStack) :=
    ⟨h.agrees, run⟩
  have activeR : AtThread l.tid x₀ (readThread .header v x₀.machine.external) := active
  have v4 : Llama2c.word v 4 = S - BitVec.ofNat 64 72 :=
    ((argsOf_get64 _ 4 (by decide)).symm.trans (congrArg (Value.get 64) (readVal activeR 4 (by decide) (by decide)))).symm.trans h.frame.rsp
  have v5 : Llama2c.word v 5 = S + 8 + 368 :=
    ((argsOf_get64 _ 5 (by decide)).symm.trans (congrArg (Value.get 64) (readVal activeR 5 (by decide) (by decide)))).symm.trans h.frame.rbp
  have fpEq : Fread.fp d = fp := args.file.trans
    (((argsOf_get64 _ 0 (by decide)).symm.trans (congrArg (Value.get 64) (headerBlockVal active 0 (by decide) headerLiveRax))).symm.trans h.fpAt)
  have fsEq : Llama2c.word d.args 53 = 0x418078 := (congrArg Prod.fst args.controls).trans
    ((congrArg (Value.get 64) (readVal activeR 53 (by decide) (by decide))).symm.trans h.frame.fs)
  have slotEq : Build.slot v = root - 1056 := by
    change Llama2c.word v 4 - 8 = _; rw [v4]; dsimp [root]; bv_omega
  have spEq : d.rsp = root - 1056 := args.stack.trans slotEq
  have dstEq : Fread.dst d = root - 572 := by
    change Llama2c.word w 7 = _; rw [args.dst]; change Llama2c.word v 5 + 28 = _; rw [v5]; dsimp [root]; bv_omega
  have size4 : (Fread.size d).toNat = 4 := by change (Llama2c.word w 6).toNat = 4; rw [args.size]; rfl
  have push : KeptBytes k d.mem [(Build.slot v, 8)] := KeptBytes.store k (Build.slot v) Build.Field.header.pc
  have win := h.frame.heap.window
  have winK := win.of_space (timersSpaceEq times)
  have winD := winK.of_space push.space
  have low : 32712 ≤ root.toNat := win.low
  have high := win.high
  change root.toNat + 56 ≤ Memory.userLimit at high
  have floorW : 0x419000 ≤ root.toNat - 32712 := h.frame.layout.stackBase
  have slotNat : (Build.slot v).toNat = root.toNat - 1056 := slotEq ▸ win.at_ (k := 1056) (by decide)
  have spNat : d.rsp.toNat = root.toNat - 1056 := spEq ▸ win.at_ (k := 1056) (by decide)
  have scratchNat : (d.rsp - 256).toNat = root.toNat - 1312 := by
    rw [spEq, BitVec.sub_sub]; exact win.at_ (k := 1312) (by decide)
  have dstNat : (Fread.dst d).toNat = root.toNat - 572 := dstEq ▸ win.at_ (k := 572) (by decide)
  have errnoEq : Musl.errnoSlotOf d.args d.mem = 0x4180ac := by
    change memLoad d.mem (Llama2c.word d.args 53) 64 + 52 = _
    rw [fsEq, push.load (a := 0x418078) (n := 64) (by decide) (fun r hr => by
      obtain rfl := List.mem_singleton.mp hr
      exact winK.injective.apart (by decide) (by dsimp only; rw [slotNat]; omega)
        (.inl (by change 0x418078 + 8 ≤ (Build.slot v).toNat; rw [slotNat]; omega))),
      timersMemLoadEq times, h.frame.heap.errno.2.1]; decide
  obtain ⟨_, own, _, _⟩ := h.file.stdio.heapFiles ⟨fp, .tokenizer⟩ List.mem_cons_self
  have inv := h.frame.heap.inv
  have fpLow := (FileHeap.allocationAccess inv own).1.1
  let stack := windowRange root 32712 56
  have baseNat : stack.1.toNat = root.toNat - 32712 := win.at_ (k := 32712) (by decide)
  have subStack {a : Ptr} {n : Nat} (lo : root.toNat - 32712 ≤ a.toNat)
      (hi : a.toNat + n ≤ root.toNat + 56) : Within (a,n) stack := by
    refine ⟨baseNat ▸ lo, ?_⟩
    change a.toNat + n ≤ stack.1.toNat + (32712 + 56); rw [baseNat]; omega
  have apartWrites {a : Ptr} {n : Nat} (lim : a.toNat + n ≤ Memory.userLimit)
      (st : NumDisjoint (a,n) stack) (file : NumDisjoint (a,n) (fp,allocationBytes))
      (err : NumDisjoint (a,n) (0x4180ac,4)) :
      ∀ r ∈ Basic.Frame.freadWrites d, Apart d.mem a n r.1 r.2 := by
    intro r hr
    simp only [Basic.Frame.freadWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · apply winD.injective.apart lim (by dsimp only; rw [scratchNat]; omega)
      exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ (subStack (by rw [scratchNat]; omega) (by rw [scratchNat]; omega)) st
    · rw [fpEq]; exact winD.injective.apart lim fpLow file
    · rw [size4]; apply winD.injective.apart lim (by dsimp only; rw [dstNat]; omega)
      exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ (subStack (by rw [dstNat]; omega) (by rw [dstNat]; omega)) st
    · rw [errnoEq]; exact winD.injective.apart lim (by decide) err
  have staticStack {a : Ptr} {n : Nat} (hi : a.toNat + n ≤ 0x4180ac) : NumDisjoint (a,n) stack :=
    .inl (by change a.toNat + n ≤ stack.1.toNat; rw [baseNat]; omega)
  have dataForeign {a : Ptr} {n : Nat} (lo : 0x416fa0 ≤ a.toNat) (hi : a.toNat + n ≤ 0x4181c0) :
      FileHeap.Foreign (heapEnv l) a n := ⟨_, h.frame.layout.dataSeg, lo, hi⟩
  have fsApart : ∀ r ∈ Basic.Frame.freadWrites d, Apart d.mem (Llama2c.word d.args 53) 8 r.1 r.2 := by
    rw [fsEq]
    exact apartWrites (by decide) (staticStack (by decide))
      (alloc_foreign inv own (dataForeign (by decide) (by decide))).symm (.inl (by decide))
  obtain ⟨surv, view⟩ := FreadCurrent.freadCurrent_frame ready (by change 256 ≤ d.rsp.toNat; rw [spNat]; omega)
    (by change d.rsp.toNat + 8 ≤ _; rw [spNat]; omega) (fpEq ▸ fpLow)
    (by change (Fread.dst d).toNat + (Fread.size d).toNat ≤ _; rw [size4, dstNat]; omega) fsApart post
  change Memory.space out.store = Memory.space d.mem at view
  have space := (timersSpaceEq last).trans (view.trans (push.space.trans (timersSpaceEq times)))
  have keep {p : Ptr} (hp : p.toNat + 1 ≤ Memory.userLimit)
      (st : NumDisjoint (p,1) stack) (file : NumDisjoint (p,1) (fp,allocationBytes))
      (err : NumDisjoint (p,1) (0x4180ac,4)) : memByte x.machine.external p = memByte x₀.machine.external p := by
    rw [timersMemByteEq last]
    have lo : p.toNat < Memory.userLimit := by omega
    have byte : memByte out.store p = memByte d.mem p := by
      by_cases mapped : (Memory.space d.mem).mappingAt? p.toNat = none
      · rw [memByte_kernel _ _ lo, memByte_kernel _ _ lo, view]
        have loc : Memory.location (Memory.space d.mem) p.toNat = none := by
          simp only [Memory.location, AddressSpace.resolve, mapped, Option.bind_none, Option.map_none]
        simp only [Memory.byte, loc]
      · exact surv.bytes _ lo mapped (apartWrites hp st file err)
    rw [byte, push.bytes _ lo (fun r hr => by
      obtain rfl := List.mem_singleton.mp hr
      apply winK.injective.apart hp (by dsimp only; rw [slotNat]; omega)
      exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ (subStack (by rw [slotNat]; omega) (by rw [slotNat]; omega)) st)]
    exact timersMemByteEq times p
  have staticByte {p : Ptr} (hi : p.toNat + 1 ≤ 0x4180ac) (area : FileHeap.Foreign (heapEnv l) p 1) :
      memByte x.machine.external p = memByte x₀.machine.external p :=
    keep (p := p) (Nat.le_trans hi (by decide)) (staticStack hi) (alloc_foreign inv own area).symm (.inl hi)
  have dataLoad {p : Ptr} {bits : Nat} (lo : 0x416fa0 ≤ p.toNat) (hi : p.toNat + bits / 8 ≤ 0x4180ac) :
      memLoad x.machine.external p bits = memLoad x₀.machine.external p bits := by
    apply memLoad_congr
    intro i hi'
    have pos := toNat_add_ofNat (Nat.le_trans hi (by decide)) hi'
    exact staticByte (by rw [pos]; omega) (dataForeign (by rw [pos]; omega) (by rw [pos]; omega))
  have img := front.stdioImage
  have pipes := (timersPipesEq last).trans ((freadCurrent_kernelKeep (l := l) post).pipes.trans
    ((FreadKernelKeep.kept (l := l) push).pipes.trans (timersPipesEq times)))
  refine ⟨by rw [space]; exact front.zero, front.fresh, ?_, ?_, front.retained, ?_, ?_⟩
  · refine ⟨⟨fun q n lo hi => ⟨(img.1.access q n lo hi).1, Accessible.of_space' space (img.1.access q n lo hi).2⟩,
        fun q lo hi => ?_, img.1.inj.of_space space⟩, (dataLoad (by decide) (by decide)).trans img.2.1, ?_⟩
    · exact (staticByte (by omega) ⟨(0x413000, 0x2de8), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), lo, hi⟩).trans (img.1.byte q lo hi)
    · intro eof
      have old : (Musl.Stdio.field x₀.machine.external Musl.Stdio.stdin 0 32 &&& 16) ≠ 0 := by
        unfold Musl.Stdio.field at eof ⊢; rwa [dataLoad (by decide) (by decide)] at eof
      simpa only [Llama2c.pipeBytes, KernelData.pipe?, pipes] using img.2.2 old
  · obtain ⟨nom, abi, _, _, _, eqOut⟩ := id post
    rw [mx, eqOut]
    exact (congrArg Prod.snd abi.2.2.2.2.2.2.2.2).trans ((congrArg Prod.snd args.controls).trans
      ((congrArg (fun u : Value => mxcsrControlBits (u.get 32)) (headerBlockVal active 39 (by decide) (by change (39,39) ∈ entryMap (Fn.build_tokenizer.live 8); decide)).symm).trans front.controls))
  · intro a ha i hi
    have ownA := front.retained a ha
    have rd := (FileHeap.allocationAccess inv ownA).1
    have pos := toNat_add_ofNat rd.1 hi
    have subA : Within (a.1 + BitVec.ofNat 64 i, 1) a := ⟨by dsimp only; rw [pos]; omega, by dsimp only; rw [pos]; omega⟩
    have ne : a ≠ (fp,allocationBytes) := by intro eq; exact front.fresh _ (eq ▸ ha)
    have file := Build.apartMembers (Calloc.allocs_disjoint inv) ownA own ne
    exact (keep (by rw [pos]; have := rd.1; omega)
      (NumDisjoint.within subA ⟨Nat.le_refl _, Nat.le_refl _⟩ (alloc_foreign inv ownA h.frame.layout.stackForeign))
      (NumDisjoint.within subA ⟨Nat.le_refl _, Nat.le_refl _⟩ file)
      (NumDisjoint.within subA ⟨Nat.le_refl _, Nat.le_refl _⟩ (alloc_foreign inv ownA (dataForeign (a := 0x4180ac) (n := 4) (by decide) (by decide))))).trans
      (front.memory.bytes a ha i hi)
  · have gs := front.memory.gs
    exact ⟨⟨gs.1.1, Accessible.of_space' space gs.1.2⟩, (dataLoad (by decide) (by decide)).trans gs.2⟩

end ProvableZdr.Llama2c.Parts.Tokenizer
