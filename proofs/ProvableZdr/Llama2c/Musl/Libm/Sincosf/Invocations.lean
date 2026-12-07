import ProvableZdr.Llama2c.Musl.Libm.Sincosf.Context

namespace ProvableZdr.Llama2c.Musl.Libm.Sincosf
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.sincosf

def child (c : Call) (v : Regs) (before : KernelData) (pc : BitVec 64) : Call :=
  ⟨v, memStore before (slot c 80) pc⟩

structure Site (cm : CodeMap) (π : Placement) (c : Call) (v : Regs) (before : KernelData) (pc : BitVec 64) : Prop
    extends Pre cm π c, Registers c 80 v where
  prior : BodyMem c before
  pcLow : pc.toNat < Memory.userLimit

namespace Site
variable {cm : CodeMap} {π : Placement} {c : Call} {v : Regs} {m : KernelData} {pc : BitVec 64}
variable (s : Site cm π c v m pc)
include s

theorem frame : BodyMem c (child c v m pc).mem :=
  s.prior.storeSlot s.toMemPre pc (by decide) (by decide)

theorem retVal : (child c v m pc).ret = pc := by
  change memLoad (memStore m (slot c 80) pc) (Value.get 64 v[4]) 64 = pc
  rw [s.sp]
  exact memLoad_memStore_kernel cm _ _ (by decide) (by decide) _
    (s.prior.total.writable (s.wstack (by decide) (by decide)))

theorem returnable : (child c v m pc).Returnable := by
  refine ⟨?_, s.retVal.symm ▸ s.pcLow⟩
  change Readable (child c v m pc).mem (Value.get 64 v[4]) 8
  rw [s.sp]
  exact s.frame.total.readable (s.rstack (by decide) (by decide))

theorem accepts {o : CFG.Output Value KernelData Reg.count} (abi : (child c v m pc).Returns o) :
    Frame.accepts (some ⟨64, pc⟩) o.tag = true := by rw [abi.1, s.retVal]; simp

theorem resume {o : CFG.Output Value KernelData Reg.count} (abi : (child c v m pc).Returns o)
    (mem : BodyMem c o.store) : Ready cm π c o.values o.store := by
  obtain ⟨_, rsp, bx, bp, _, r13, _, r15, ctrl⟩ := abi
  refine ⟨s.toPre, ⟨?_, bx.trans s.bx, bp.trans s.bp, r13.trans s.r13, r15.trans s.r15,
    ctrl.trans s.controls⟩, mem⟩
  change Value.get 64 o.values[4] = Value.get 64 v[4] + 8 at rsp
  rw [rsp, s.sp]
  unfold slot
  bv_omega

theorem polyPre {coeff : List (BitVec 64)} (ro : ∀ a ∈ coeff, Readable c.mem a 8) :
    (polynomialSpec coeff).pre (child c v m pc) v (child c v m pc).mem :=
  ⟨⟨rfl,rfl⟩, s.returnable, MxcsrMasked.of_saved s.controls s.masks, fun a ha => s.frame.total.readable (ro a ha)⟩

theorem remSlots (out : word v 7 = slot c 48) :
    RemPio2f.bpSlot (child c v m pc) = slot c 88 ∧ RemPio2f.bxSlot (child c v m pc) = slot c 96 ∧
      RemPio2f.output (child c v m pc) = slot c 48 := by
  refine ⟨?_, ?_, out⟩
  all_goals simp only [RemPio2f.bpSlot, RemPio2f.bxSlot, Call.rsp, child, word]
  all_goals rw [s.sp]
  all_goals unfold slot; bv_omega

theorem remPre (out : word v 7 = slot c 48) (small : RemPio2f.small v) :
    (RemPio2f.spec cm (placement π.sym "__rem_pio2f")).pre (child c v m pc) v (child c v m pc).mem := by
  have ⟨bp, bx, dst⟩ := s.remSlots out
  have sp : (child c v m pc).rsp = slot c 80 := s.sp
  refine ⟨⟨rfl, rfl⟩, ⟨⟨s.returnable, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    small, MxcsrMasked.of_saved s.controls s.masks, remReads_kept s.frame.total s.consts.rem⟩⟩
  all_goals simp only [bp, bx, dst, sp]
  all_goals first
    | exact s.frame.total.writable (s.wstack (by decide) (by decide))
    | exact s.frame.total.readable (s.rstack (by decide) (by decide))
    | exact Apart.of_space' s.frame.total.space
        (s.stackApart (by decide) (by decide) (by decide) (by decide) (by decide))

theorem remFrame {o : CFG.Output Value KernelData Reg.count} (out : word v 7 = slot c 48)
    (frame : KeptBytes (child c v m pc).mem o.store (RemPio2f.footprint (child c v m pc))) : BodyMem c o.store := by
  apply s.frame.absorb frame
  intro w hw
  have ⟨bp,bx,dst⟩ := s.remSlots out
  simp only [RemPio2f.footprint, bp, bx, dst, List.mem_cons, List.not_mem_nil, or_false] at hw
  refine ⟨(slot c 96,64), by simp [scratch], ?_⟩
  have low := s.stackLo
  have a := s.slotNat (d := 96) (by decide)
  have b := s.slotNat (d := 88) (by decide)
  have d := s.slotNat (d := 48) (by decide)
  have hi := (s.rstack (d := 96) (n := 64) (by decide) (by decide)).1
  rcases hw with rfl | rfl | rfl <;> dsimp only <;> omega

end Site

variable {img : Image KernelData} {π : Placement}

theorem polyCall {c v m pc g j body n coeff B} (site : Site img.code π c v m pc)
    (ro : ∀ a ∈ coeff, Readable c.mem a 8)
    (sat : SatisfiesWithin img g (polynomialSpec coeff) (fun _ => B))
    (lookup : img.func "sincosf" = some (ir π)) (target : (ir π).blocks j = some body)
    (cont : ∀ w m', Ready img.code π c w m' → Blocks.Run img (post c) n ⟨"sincosf",j,0,⟨w,body,m'⟩,[]⟩) :
    Blocks.Continues img (post c) ((B + 1) + n) (.ofOption
      (Thread.enterFn img g v (child c v m pc).mem [.call "sincosf" j (some ⟨64,pc⟩)])) := by
  apply Blocks.afterCall sat (site.polyPre ro) lookup target
  rintro o ⟨abi, heq, _⟩
  exact ⟨site.accepts abi, cont _ _ (site.resume abi (heq ▸ site.frame))⟩

theorem remCall {c v m pc j body n} (site : Site img.code π c v m pc) (out : word v 7 = slot c 48)
    (small : RemPio2f.small v) (look : Lookups img π) (target : (ir π).blocks j = some body)
    (cont : ∀ w m', Ready img.code π c w m' → Blocks.Run img (post c) n ⟨"sincosf",j,0,⟨w,body,m'⟩,[]⟩) :
    Blocks.Continues img (post c) ((44 + 1) + n) (.ofOption
      (Thread.enterFn img "__rem_pio2f" v (child c v m pc).mem [.call "sincosf" j (some ⟨64,pc⟩)])) := by
  apply Blocks.afterCall (RemPio2f.within look.rem) (site.remPre out small) look.self target
  rintro o ⟨abi, frame, _⟩
  exact ⟨site.accepts abi, cont _ _ (site.resume abi (site.remFrame out frame))⟩

end ProvableZdr.Llama2c.Musl.Libm.Sincosf
