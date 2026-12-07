import P256.Proofs.SecretKeyFromBytes.Scalar.Finish.State
import P256.Proofs.Program.Call
import P256.Proofs.SecretKeyFromBytes.Scalar.Equal.Correct
import P256.Proofs.SecretKeyFromBytes.Scalar.Equal.Representation

set_option autoImplicit false

namespace P256.Proofs.SecretKeyFromBytes.Scalar.Finish

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open P256.Proofs.SecretKeyWrapper
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem equal_call_exact [bindings : Bindings] {s t : RamState} {input : ByteArray} {d : Nat}
    (hc : ValidCall secretKeyFromBytes s [input])
    (hb : MachineRamUnitStrideDecodable bindings s)
    (hm : SupportedIntegerMachineState bindings.processor s)
    (state : PreparedState s t d) :
    ∃ u, (∃ v, Advances (returnBoundary s) 1 t v ∧ Equal.Pre v (returnBoundary s) ∧
      stackPtr v = stackPtr s-224 ∧ stackTop v = 0x101bfa ∧
      v.regValue .rdi = stackPtr s-112 ∧ v.regValue .rdx = stackPtr s-216) ∧
      Advances (returnBoundary s) 47 t u ∧ Stage s u ∧ u.RIP = 0x101bfa ∧
      (u.regValue .rax).setWidth 8 = (if d=0 then 1 else 0) ∧
      AgreesExcept ([.mem (stackPtr s-224) 8,.reg 4] ++ Equal.clobbers) t u := by
  obtain ⟨slices,call⟩ := hc
  have hc : ValidCall secretKeyFromBytes s [input] := ⟨slices,call⟩
  have hs : Stack.Valid s 560 := call.stackAvailable.1
  obtain ⟨v,hv,rv,loadedv,ev,memv⟩ := call_rel32_exists call.stackAvailable.1
    (call_stack_avoids call) (outer_boundary call hm hb)
    (readyToStep state.machine state.bindingsSupported) state.loaded state.allocated
    216 0x1bf5 0x17676 state.rsp state.rip (by decide) (by decide)
    (by decide) (by decide +kernel) (inProgram_of_textOffset 0x19270 (by decide))
  change (callEffect (fun _ => 0x119270) 0x101bfa t).Holds t v at ev
  have push : pushAddr t = stackPtr s-224 := by
    rw [pushAddr,state.rsp,BitVec.sub_sub]
    rfl
  have fv : AgreesExcept [.reg 4,.mem (stackPtr s-224) 8,.rip] t v := by
    simpa only [pushEffect_components,push] using ev.agrees
  have spv : stackPtr v = stackPtr s-224 := ev.writes.1.trans push
  have grow := fun a ha => fv.grow a (state.allocated a ha)
  have loc : stackPtr t+104#64 = stackPtr s-112 := by
    rw [state.rsp]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  have di : v.regValue .rdi = stackPtr s-112 :=
    ((fv.read (n:=64) (r:=7) (by simp)).trans state.rdi).trans loc
  have dx : v.regValue .rdx = stackPtr s-216 :=
    ((fv.read (n:=64) (r:=2) (by simp)).trans state.rdx).trans state.rsp
  have cp : Equal.Pre v (returnBoundary s) := by
    refine ⟨rv,loadedv,ev.rip,
      (fv.read (n:=64) (r:=6) (by simp)).trans state.rsi,
      (fv.read (n:=64) (r:=1) (by simp)).trans state.rcx,?_,?_,?_,outer_boundary call hm hb,?_⟩
    · rw [di]
      exact readable_of_grow (stack_sub_readable hs (by decide) (by decide)) grow
    · rw [dx]
      exact readable_of_grow (stack_sub_readable hs (by decide) (by decide)) grow
    · rw [spv]
      exact readable_of_grow (stack_sub_readable hs (by decide) (by decide)) grow
    · change InProgram (stackTop v)
      rw [(callEffect_stack ev).1]
      exact inProgram_of_textOffset 0x1bfa (by decide)
  have keep (off : Nat) (ho : off ≤ 216) (hl : 32 ≤ off+8) (i : Nat) (hi : i<32) :
      v.external[stackPtr s-BitVec.ofNat 64 off+BitVec.ofNat 64 i]? =
        t.external[stackPtr s-BitVec.ofNat 64 off+BitVec.ofNat 64 i]? := by
    apply fv.byte
    intro c h hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals try exact hv.elim
    obtain ⟨j,hj,he⟩ := hv
    exact stack_sub_apart hs (a:=224) (b:=off) (na:=8) (nb:=32)
      (by decide) (by omega) (by decide) hl (by omega) j hj i hi he.symm
  have left : Nat256At v (v.regValue .rdi) d := by
    have scalar := state.scalar
    change Nat256At t (stackPtr t+104#64) d at scalar
    rw [loc] at scalar
    refine ⟨scalar.1,fun i hi => ?_⟩
    rw [di]
    exact (keep 112 (by decide) (by decide) i hi).trans (scalar.2 i hi)
  have right : Nat256At v (v.regValue .rdx) 0 := by
    have zero := state.zero
    rw [state.rsp] at zero
    refine ⟨zero.1,fun i hi => ?_⟩
    rw [dx]
    exact (keep 216 (by decide) (by decide) i hi).trans (zero.2 i hi)
  obtain ⟨u,fortySix,result,value⟩ := Equal.equal_correct_exact cp
  simp only [Equal.prefixEqual_nat256 left right,decide_eq_true_eq] at value
  have f : AgreesExcept ([.mem (stackPtr s-224) 8,.reg 4] ++ Equal.clobbers) t u :=
    (fv.trans result.agrees).mono (by simp [Equal.clobbers])
  have writes : WritesWithin ([.mem (stackPtr s-224) 8,.reg 4] ++ Equal.clobbers)
      #v[inlineWorkRegion s] := by
    intro c h a hv
    simp only [Equal.clobbers,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with (rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals try exact hv.elim
    exact ⟨inlineWorkRegion s,by simp,inline_work_contains hs (by decide) (by decide) hv⟩
  have sp : stackPtr u = stackPtr t := result.rsp.trans (callEffect_stack ev).2
  obtain ⟨n,hn⟩ := result.execution
  exact ⟨u,⟨v,hv,cp,spv,(callEffect_stack ev).1,di,dx⟩,hv.trans fortySix,state.toStage.after hc (hv.trans hn) result.ready f writes (sp.trans state.rsp)
    (by simp [Equal.clobbers]) (by simp [Equal.clobbers]),
    result.rip.trans (callEffect_stack ev).1,value,f⟩

theorem equal_call [bindings : Bindings] {s t : RamState} {input : ByteArray} {d : Nat}
    (hc : ValidCall secretKeyFromBytes s [input])
    (hb : MachineRamUnitStrideDecodable bindings s)
    (hm : SupportedIntegerMachineState bindings.processor s)
    (state : PreparedState s t d) :
    ∃ u, Stage s u ∧ u.RIP = 0x101bfa ∧
      (u.regValue .rax).setWidth 8 = (if d=0 then 1 else 0) ∧
      AgreesExcept ([.mem (stackPtr s-224) 8,.reg 4] ++ Equal.clobbers) t u := by
  obtain ⟨u,_,_,post⟩ := equal_call_exact hc hb hm state
  exact ⟨u,post⟩

end P256.Proofs.SecretKeyFromBytes.Scalar.Finish
