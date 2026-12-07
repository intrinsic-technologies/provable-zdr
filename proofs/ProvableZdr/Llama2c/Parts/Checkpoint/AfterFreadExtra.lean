import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFreadExtra.Space

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Musl.Stdio Basic Llama2c.Calls Llama2c.ReadCheckpoint
open Llama2c.ReadCheckpoint.CheckpointClosure Llama2c.ReadCheckpoint.CheckpointReadObligations
open Mallocng ReaderFileFrame

private theorem freadStackBounds {s : BitVec 64} (lo : 4096 ≤ s.toNat) :
    (s - 4096).toNat ≤ (s - 96 - 256).toNat ∧ (s - 96 - 256).toNat + 256 ≤ (s - 48).toNat := by
  bv_omega

/-- Each `fread` keeps `ReaderExtra`.

    Proof: The `fread` stores are its stack window, the destination (`dest`) and the FILE and its buffer on the heap; `read` maps nothing.
    `Basic.Frame.timerFreadSurvives` bounds the stores to `freadWrites`: 256 bytes below the
    caller's `rsp = sp0 - 96`, the FILE allocation, `dest` and the `errno` slot. Each is a
    `ReaderCallWrite`; the path word lies above `sp0 + 992`, and `ReaderPathApart` keeps it apart
    from the heap region holding the FILE. `AfterFreadExtra.freadSpace` keeps the address space. -/
theorem afterFreadExtra {l : Composition.Launch} :
    Llama2c.ReadCheckpoint.CheckpointReadObligations.afterFreadExtraType l := by
  intro ds0 H0 fp H c v ds ds' x y t outer o rs frame extra apart pre file args regs entry post dest
    pre' ex atY noEntry store physical kernel
  obtain ⟨⟨hArgs, hMem⟩, hReady⟩ := pre
  obtain ⟨nominal1, ⟨nominal0, hRet0, hRes0, hDf0, hExp0, hNom1Eq⟩, hExp1, hOEq⟩ := post
  have hPost : Fread.Timer.regularSpec.post c o rs := by
    refine ⟨nominal0, hRet0, hRes0, hDf0, timersTrans hExp0 hExp1, ?_⟩
    rw [hOEq, hNom1Eq]
  have g := ReaderGeom.ofFrame frame
  have gc : ReaderGeom l ds0 fp H c.mem := hMem ▸ g
  have hRsp : c.rsp = readerSp l ds0 - 96 := by
    change word c.args 4 = _; rw [args, regs.rsp]
  have hFs : word c.args 53 = 0x418078 := by rw [args]; exact regs.fs
  have tlsVal : memLoad c.mem 0x418078 64 = 0x418078 := hMem ▸ frame.statics.tls.2
  have spLo := g.spLo
  have spHi := g.spHi
  have s48 := g.spSub48
  have s96 := g.spSub96
  have s392 := g.spAdd392
  have writesOk : ∀ w ∈ Basic.Frame.freadWrites c, ReaderCallWrite l ds0 fp w := by
    intro w hw
    simp only [Basic.Frame.freadWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · left
      rw [hRsp]
      exact freadStackBounds (by omega)
    · rw [file]; exact .inr (.inr (.inr rfl))
    · rcases dest with h1 | h2
      · exact .inl h1
      · exact .inr (.inl h2)
    · have e : Musl.errnoSlotOf c.args c.mem = 0x4180ac := by
        change memLoad c.mem (word c.args 53) 64 + 0x34 = 0x4180ac
        rw [hFs, tlsVal]; decide
      rw [e]; exact .inr (.inr (.inl rfl))
  have hStack256 : 256 ≤ c.rsp.toNat := by
    rw [hRsp]; omega
  have hDst : (Fread.dst c).toNat + (Fread.size c).toNat ≤ Memory.userLimit := by
    have uLim : AddressSpace.userAddressLimit ≤ Memory.userLimit := by decide
    rcases dest with ⟨_, hi⟩ | ⟨_, hi⟩ <;> omega
  have hFsApart : ∀ w ∈ Basic.Frame.freadWrites c, Apart c.mem (word c.args 53) 8 w.1 w.2 := by
    intro w hw
    rw [hFs]
    exact gc.inj.apart (by decide) (gc.writeLow (writesOk w hw))
      (gc.writeDisjData (by decide) (by decide) (writesOk w hw))
  have hSurv : Basic.Frame.Survives x.machine.external y.machine.external
      (Basic.Frame.freadWrites c) := by
    rw [hMem, ← store]
    exact Basic.Frame.timerFreadSurvives hReady hPost hStack256 (file ▸ gc.fpLow) hDst hFsApart
  have view : Memory.space y.machine.external = Memory.space x.machine.external := by
    rw [← store, hMem]
    exact AfterFreadExtra.freadSpace hPost
  -- The path word lies above `sp0 + 992`.
  let p := reg (atPrefix l ds0) .rdi
  have path := frame.cut0.extra.modelPath
  have high : (readerSp l ds0 + 24 + 968).toNat ≤ p.toNat := path.2.2.2.2.1
  have top := frame.statics.top
  have limit : AddressSpace.userAddressLimit + 992 < 2^64 := by decide
  have high' : (readerSp l ds0).toNat + 992 ≤ p.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add] at high
    change (((readerSp l ds0).toNat + 24) % 2^64 + 968) % 2^64 ≤ p.toNat at high
    omega
  -- The FILE lies in a heap region of `H`, apart from the path word.
  have fileApart : NumDisjoint (p, 8) (fp, allocationBytes) := by
    obtain ⟨r, hr, _, lo, hi⟩ := g.inv.1.allocsGroup _ g.own
    have sep : NumDisjoint (p, 8) r.range := apart r.range (List.mem_map_of_mem hr)
    change p.toNat + 8 ≤ r.base.toNat ∨ r.base.toNat + r.len ≤ p.toNat at sep
    change r.base.toNat ≤ fp.toNat at lo
    change fp.toNat + allocationBytes ≤ r.base.toNat + r.len at hi
    change p.toNat + 8 ≤ fp.toNat ∨ fp.toNat + allocationBytes ≤ p.toNat
    omega
  have sepW : ∀ w, ReaderCallWrite l ds0 fp w → NumDisjoint (p, 8) w := by
    intro w hw
    rcases hw with ⟨_, hi⟩ | ⟨_, hi⟩ | rfl | rfl
    · exact .inr (by change w.1.toNat + w.2 ≤ p.toNat; omega)
    · exact .inr (by change w.1.toNat + w.2 ≤ p.toNat; omega)
    · exact .inr (by change 0x4180ac + 4 ≤ p.toNat; omega)
    · exact fileApart
  have load : memLoad y.machine.external p 64 = memLoad x.machine.external p 64 :=
    hSurv.load (Frame.Mapped.of_readable extra.pathRead) fun w hw =>
      g.inj.apart extra.pathRead.1 (g.writeLow (writesOk w hw)) (sepW w (writesOk w hw))
  refine ⟨Musl.Stdio.Exit.readableOfSpace view extra.pathRead, load.trans extra.pathLoad, ?_,
    extra.unmapped.of_view view (kernel.fileSystem.trans frame.kernel.fileSystem.symm)⟩
  rw [view]
  exact extra.pathBytes.ofLoad rfl view load

end ProvableZdr.Llama2c.Parts.Checkpoint
