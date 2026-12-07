import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Forms

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option Elab.async false

def Decoded (s : KernelState) := ∃ f, X86.Decode.selectForm features64 (fetchBytes s)=.ok f ∧ AllowedIn s f

/-- The actual fifteen-byte fetch, at every main and strcmp instruction,
including the two mode comparisons. -/
theorem mainOrStrcmpDecoded {tid x t} (at_ : AtThread tid x t) (fn : t.fn="main" ∨ t.fn="strcmp") :
    Decoded x.machine := by
  obtain ⟨e,found,hrip⟩ := at_.relation.boundary.rip
  have checked : Forms.table e=true := by
    rcases fn with h|h <;> rw [h] at found
    · exact (Option.some.inj ((show Img.image.entry "main"=some ⟨Img.Fn.main.fn,Img.place_main⟩ from rfl).symm.trans found)) ▸ Forms.mainTable
    · exact (Option.some.inj ((show Img.image.entry "strcmp"=some ⟨Img.Fn.strcmp.fn,Img.place_strcmp⟩ from rfl).symm.trans found)) ▸ Forms.strcmpTable
  let j := e.fn.code.firsts.get t.label+t.index
  let pc := e.place.pc e.fn.code j
  change (Machine.ThreadContext.capture x.machine).RIP=pc at hrip
  have yes := List.all_eq_true.mp checked _ (List.mem_cons.mpr (Linux.Decode.get_mem_vals e.fn.code.offsets j))
  change (decide (0x401000≤pc.toNat ∧ pc.toNat+15≤0x401000+69718) &&
    Forms.clean (X86.Decode.selectForm features64 (Forms.fetchWindow pc)))=true at yes
  rw [Bool.and_eq_true] at yes
  obtain ⟨bounds,form⟩ := yes
  obtain ⟨lo,hi⟩ := of_decide_eq_true bounds
  obtain ⟨_,task,user⟩ := at_.running.user
  obtain ⟨⟨sid,code,spaces⟩,_,_⟩ := at_.agrees.machine ⟨tid,_,at_.running.position⟩
  obtain ⟨_,ft,same⟩ := spaces tid _ at_.running.position
  rw [task] at ft; cases ft
  obtain ⟨sp,mapped,_⟩ := id code
  have cur : x.machine.external.currentSpace?=some sp := by
    simp only [KernelData.currentSpace?,KernelData.currentTask?,at_.running.current,Option.bind_some,task,same,mapped]
  have linked : ∀ b∈Img.load1Section.toCodeMap, b∈Img.image.code :=
    fun _ hb => Prelude.ImageSections.mem_toCodeMap.mpr ⟨_,List.mem_singleton_self _,hb⟩
  have read := Linux.Decode.readPrefix_section code mapped linked (by decide +kernel) lo hi
  have sameBytes : fetchBytes x.machine=Forms.fetchWindow pc := by
    unfold fetchBytes Forms.fetchWindow
    simp only [cur,hrip]
    rw [read]; rfl
  rw [←sameBytes] at form
  cases eq : X86.Decode.selectForm features64 (fetchBytes x.machine) with
  | error _ => rw [eq] at form; cases form
  | ok f =>
    rw [eq] at form
    change (!Forbidden f)=true at form
    exact ⟨f,eq,by simp only [AllowedIn,allowedAt,form,Bool.true_or]⟩

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
