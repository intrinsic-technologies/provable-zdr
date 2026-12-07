import ProvableZdr.Llama2c.Main.Startup.Tls

namespace ProvableZdr.Llama2c.Main.Startup
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl
open LinuxUserPrelude (LoadedWith)
open Span

/-- Every input reached from the frozen process entry satisfies the installed
    __init_libc contract, including the nested __init_tls precondition. -/
theorem libcOk {s tid launch input c} (load : LoadedWith Spec.P Img.elfBytes input launch s tid)
    (tidLimit : tid.val < pidMaxLimit)
    (h : Input s c) : InitLibcOk syms Img.code c := by
  let raw := Boot.initialRsp s
  have av : c.auxv=auxp raw := by
    rw [InitLibcCall.auxv,h.envs,h.envp]; change raw+112+8=raw+120; bv_omega
  have env : PointersAt c.mem c.envp c.envs := h.envp ▸ h.envs ▸ h.tables.env
  have aux : AuxvAt c.mem c.auxv c.aux := av ▸ h.tables.vector
  have pn : c.prognameFull syms=c.pn := ite_eq_left h.name.2.1
  have str : CStringAt c.mem (c.prognameFull syms) c.name := pn ▸ h.name.2.2
  obtain ⟨wr,pair,below⟩ := libcFrame h (Musl.Stdio.LaunchImage.dataAtLaunch load)
  refine ⟨h.df,h.wide,h.aligned,codeLow,h.ret.1,?_,env,aux,str,fun z => (h.name.2.1 z).elim,
    wr,pair,?_,fun _ _ atTls => tlsOk load tidLimit h atTls,fun sec => (h.tables.plain sec).elim⟩
  · rw [h.ret.2]; decide
  · intro w hw
    have ⟨low,slot⟩ := below w hw
    have top := h.tables.range
    have rap {a : BitVec 64} {n : Nat} (bound : a.toNat+n≤Memory.userLimit) (above : raw.toNat≤a.toNat) :
        Apart c.mem a n w.1 w.2 :=
      h.injective.apart bound (wr w hw).1.1 (Or.inr (Nat.le_trans low above))
    have add (i : Nat) (hi : i<464) := toNat_add_ofNat h.tables.range hi
    obtain ⟨ptr,args,ptr0⟩ := h.argv
    exact ⟨rap env.1.1 (by rw [h.envp]; exact Nat.le.intro ((add 112 (by decide)).symm)),
      rap aux.1.1 (by rw [av]; exact Nat.le.intro ((add 120 (by decide)).symm)),
      rap str.1.1 (by rw [pn,ptr0]; exact (args.strings 0).1),slot⟩

/-- Saved by _start_c and the __libc_start_main prologue; these four
    return and callee-save slots stay outside every startup write. -/
def outerSlots : List Span := [.stack 8 8,.stack 16 8,.stack 24 8,.stack 32 8]

theorem callerFrame {s c} (h : Input s c) :
    c.CallerFrame syms (outerSlots.map (fun x => (atRsp (Boot.initialRsp s) x).1)) := by
  let raw := Boot.initialRsp s
  have ap {ys : List Span} (ok : ys.all valid=true)
      (sep : outerSlots.all (fun x => ys.all (separate x))=true) :
      ApartAll c.mem (outerSlots.map fun x => (atRsp raw x).1) (ys.map (atRsp raw)) := by
    intro a ha w hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    have len : (atRsp raw x).2=8 := by
      simp only [outerSlots,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> rfl
    rw [←len]
    exact listsApart h (by decide : outerSlots.all valid=true) ok sep (List.mem_map_of_mem hx) hw
  refine ⟨?_,?_,fun sec => (h.tables.plain sec).elim⟩
  · rw [writeSpans h]; exact ap (by decide) (by decide)
  · intro args m atTls
    rw [tlsWriteSpans h atTls]
    exact fun a ha w hw => Apart.of_space' atTls.kept.bytes.1 (ap (by decide : tlsWrites.all valid=true) (by decide) _ ha _ hw)

end ProvableZdr.Llama2c.Main.Startup
