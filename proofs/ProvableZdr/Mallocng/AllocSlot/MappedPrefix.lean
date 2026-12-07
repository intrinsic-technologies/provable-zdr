import ProvableZdr.Mallocng.AllocSlot.PublishRun
import ProvableZdr.Mallocng.AllocSlot.MappedPrepare

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Regs StepsLe savedControls)

/-- On a successful mapping, the two lifted blocks compute the number of
active slots, write the map length, and set up every register read by the
common initializer. The clamp handles strides larger than one page. -/
theorem mapped_initPrefix {E H m g} (v : Regs) (s : List (Frame KernelData)) (inv : HeapInv E m H) (code : E.code=image.code)
    (back : HasBacking H g) (slot : AreaSlot H g.addr) (stride count pages : Nat)
    (width : 16≤stride) (cap : stride<2^64) (pos : 0<count) (countBound : count≤32)
    (last : g.lastIdx=count-1) (active : g.activeIdx=min (count-1) (4080/stride-1))
    (ctx : word v 15=ctxAddr) (c12 : word v 12=BitVec.ofNat 64 g.sc) (c14 : word v 14=BitVec.ofNat 64 g.sc)
    (ptr : word v 5=g.addr) (base : word v 6=g.group) (sz : word v 10=BitVec.ofNat 64 (4096*pages))
    (divisor : word v 13=BitVec.ofNat 64 stride) (cnt : word v 3=BitVec.ofNat 64 count) :
    ∃ u, StepsLe image 32 (blk 67 Fn.alloc_slot.b67 v m s) (blk 69 Fn.alloc_slot.b69 u (mappedSetup m g.addr pages) s) ∧
      InitRegs u g ∧ word u 4=word v 4 ∧ u[22]=v[22] ∧ savedControls u=savedControls v := by
  have area := back.initArea inv.1.layout inv.2.1 slot code
  obtain ⟨read,write⟩ := area.metaRW 32 8 (by decide)
  obtain ⟨w,run,quotient,lastW,keep⟩ := b67_mapped v m s g.addr pages stride count (by omega) cap ptr sz divisor cnt read write
  let m1 := memStore m (g.addr+32) (mappedWord pages (memLoad m (g.addr+32) 64))
  have kw (i : Nat) (hi : i<Reg.count := by decide) (n0 : i≠0 := by decide) (n8 : i≠8 := by decide)
      (n10 : i≠10 := by decide) : word w i hi=word v i hi := congrArg (Value.get 64) (keep i hi n0 n8 n10)
  have index : word w 8=BitVec.ofNat 64 (count-1) := lastW.trans
    ((show ∀ k, k<33 → 0<k → ((BitVec.ofNat 64 k-1).setWidth 32).setWidth 64=BitVec.ofNat 64 (k-1) by decide) _ (by omega) pos)
  have counter : Writable image.code m1 (ctxAddr+12) 4 := by
    have src := inv.2.1.ctxRW.2
    rw [code] at src
    exact (src.sub (by decide) (by decide)).memStore _ _
  have qbound : 4080/stride<256 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  obtain ⟨u,lastStep,countU,activeU,keeps⟩ := b68_mapped w m1 s qbound pos countBound quotient ((kw 3).trans cnt) index counter
  have ku (i : Nat) (hi : i<Reg.count := by decide) (n0 : i≠0 := by decide) (n2 : i≠2 := by decide)
      (n7 : i≠7 := by decide) (n20 : i≠20 := by decide) : word u i hi=word w i hi :=
    congrArg (Value.get 64) (keeps i hi n0 n2 n7 n20)
  have cEq : g.lastIdx+1=count := by omega
  refine ⟨u,(StepsLe.blockAt (n:=16) func_alloc_slot run (by decide)).trans
    (StepsLe.blockAt (n:=16) func_alloc_slot lastStep (by decide)),
    ⟨(ku 15).trans ((kw 15).trans ctx),(ku 12).trans ((kw 12).trans c12),(ku 14).trans ((kw 14).trans c14),
      (ku 5).trans ((kw 5).trans ptr),(ku 6).trans ((kw 6).trans base),cEq ▸ countU,
      cEq ▸ (ku 3).trans ((kw 3).trans cnt),active ▸ activeU,last ▸ (ku 8).trans index⟩,
    (ku 4).trans (kw 4),?_,?_⟩
  · exact (keeps 22 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (keep 22 (by decide) (by decide) (by decide) (by decide))
  · unfold savedControls; rw [keeps 53,keeps 39,keep 53,keep 39] <;> decide

end ProvableZdr.Mallocng.AllocSlot
