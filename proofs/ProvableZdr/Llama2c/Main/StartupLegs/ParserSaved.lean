import ProvableZdr.Llama2c.Main.StartupLegs.ParserSpan
import ProvableZdr.Llama2c.Main.StartupLegs.Banks
import ProvableZdr.Llama2c.Main.Argv.ReturnFrame
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Words

namespace ProvableZdr.Llama2c.Composition.Startup
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Llama2c ProvableZdr.Llama2c.Main Concrete
set_option maxRecDepth 16000

theorem Parsing.store {l ds H} (a : Parsing l ds H) : a.call.mem = (atPrefix l ds).external :=
  (Thread.enterFn_store a.entry).symm.trans ((ProvableZdr.Llama2c.Main.Startup.Status.runningRel a.agrees a.running).store.trans
    (congrArg (·.external) a.state))

private theorem Parsing.rsp {l ds H} (a : Parsing l ds H) : a.call.rsp = reg (atPrefix l ds) .rsp := by
  have h := mainRegisters a.agrees a.running a.entry ⟨4,by decide⟩ (by decide)
  rw [a.state] at h
  have eq := congrArg (Value.get 64) h
  exact eq.trans (by simp only [argsOf_get]; rfl)

private theorem Parsing.returnPC {l ds H} (a : Parsing l ds H) : a.call.ret = 0x405ef3 := by
  have rd := a.geometry.frame.readAt 976 8 (by decide) (by decide)
  have address : Argv.sp a.call-8+BitVec.ofNat 64 976 = a.call.rsp := by unfold Argv.sp; bv_omega
  rw [address,a.store] at rd
  have word : Word (atPrefix l ds) a.call.rsp 8 0x405ef3 := a.rsp ▸ a.cut.saved
  have limit := argvLimit a.geometry
  have upper := a.geometry.upper
  have load := BuildTokenizerSampler.loadOfWord rd (by decide) (by omega) word (by decide)
  change memLoad a.call.mem a.call.rsp 64 = _
  rwa [a.store]

/-- The six parsed spill slots match the registers at this execution's main entry.
    The final backing can include every accepted expiry during option processing. -/
theorem Parsing.savedAt {l ds H} (a : Parsing l ds H) {turns : List Decision} {w m}
    (parsed : Argv.At a.call 5 w m) (z : KernelState) (actual : z = atPrefix l (ds++turns))
    (times : TimersExpired m z.external) (stack : reg z .rsp = Argv.sp a.call) :
    Saved l .parsed (ds ++ turns) := by
  let d := a.call
  let B := Argv.sp d
  have g := a.geometry
  have frame := g.returnFrame parsed (a.returnPC ▸ (by decide : (0x405ef3 : BitVec 64).toNat < Memory.userLimit))
  have eq := TimersExpired.memory times
  have view : Memory.space z.external = Memory.space m := by unfold Memory.space; rw [eq.1]
  have words (p n) := memLoad_of_mem eq.1 eq.2.1 p n
  have rd {ofs : Nat} (mem : ofs ∈ [920,928,936,944,952,960,968]) :
      Readable z.external (B+BitVec.ofNat 64 ofs) 8 := by
    have old := frame.readable ofs mem
    rw [parsed.cursor.stack] at old
    exact ⟨old.1,Accessible.of_space view old.2⟩
  have atWord {ofs : Nat} (mem : ofs ∈ [920,928,936,944,952,960,968]) (val : BitVec 64)
      (v : memLoad m (word w 4+BitVec.ofNat 64 ofs) 64 = val) :
      Word z (B+BitVec.ofNat 64 ofs) 8 val.toNat := by
    rw [parsed.cursor.stack] at v
    have limit := argvLimit g
    have upper := g.upper
    have lower := g.lower
    have size : ofs ≤ 968 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact BuildTokenizerSampler.wordOfLoad (rd mem) (by decide) (by change (a.call.rsp-968+BitVec.ofNat 64 ofs).toNat+8 ≤ _; bv_omega)
      ((words _ 64).trans v)
  have mainSp : reg (atPrefix l ds) .rsp - 968 = B := by rw [←a.rsp]
  refine ⟨ds,turns,rfl,a.here.1.1,?_⟩
  change innerFrame l .parsed _ _ ∧ reg (atPrefix l (ds++turns)) .rsp + 0 = _ ∧ _
  rw [mainSp,←actual]
  refine ⟨True.intro,by simpa using stack,?_,?_⟩
  · exact atWord (ofs:=968) (by decide) 0x405ef3 (frame.pc.trans a.returnPC)
  · intro s member
    have bank := mainRegisters a.agrees a.running a.entry
    rw [a.state] at bank
    simp only [savedRegisters,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl
    · apply atWord (ofs:=920) (by decide)
      exact frame.bx.trans ((congrArg (Value.get 64) (bank ⟨3,by decide⟩ (by decide))).trans
        (by simp only [argsOf_get]; rfl))
    · apply atWord (ofs:=928) (by decide)
      exact frame.bp.trans ((congrArg (Value.get 64) (bank ⟨5,by decide⟩ (by decide))).trans
        (by simp only [argsOf_get]; rfl))
    · apply atWord (ofs:=936) (by decide)
      exact frame.r12.trans ((congrArg (Value.get 64) (bank ⟨12,by decide⟩ (by decide))).trans
        (by simp only [argsOf_get]; rfl))
    · apply atWord (ofs:=944) (by decide)
      exact frame.r13.trans ((congrArg (Value.get 64) (bank ⟨13,by decide⟩ (by decide))).trans
        (by simp only [argsOf_get]; rfl))
    · apply atWord (ofs:=952) (by decide)
      exact frame.r14.trans ((congrArg (Value.get 64) (bank ⟨14,by decide⟩ (by decide))).trans
        (by simp only [argsOf_get]; rfl))
    · apply atWord (ofs:=960) (by decide)
      exact frame.r15.trans ((congrArg (Value.get 64) (bank ⟨15,by decide⟩ (by decide))).trans
        (by simp only [argsOf_get]; rfl))

end ProvableZdr.Llama2c.Composition.Startup
