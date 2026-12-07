import ProvableZdr.Llama2c.Musl.Fmt.Print.StringBlockDirection

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio
open Vfprintf

/-- The actual dry activation and its continuation retain the incoming DF. -/
theorem sprintfDryPassDF {c : PrintCall} {d vf} (h : SprintfEntry c) (save : SprintfChild c.toCall (stringBase c) d)
    (file : SnFileChild d (stringBase c) (stringFileZero (stringStartMem d) (stringFile (stringBase c)) 29) vf)
    (s : List (Frame KernelData)) :
    ∃ out inner w, CoreChild vf inner 0 ∧ inner.mem=dryMem vf ∧ DryResult inner (coreBase inner) out ∧
      Vfprintf.Live vf w ∧ w[22]=vf.args[22] ∧
      StepsLe image 1272 (vfEntry vf s) (Vfprintf.block 3 Fn.vfprintf.b3 w out.store s) := by
  have facts := sprintfDryFacts h save file
  have room := facts.room.room
  have front : ∃ v, (vfEntry vf s).blockStep image=.next (Vfprintf.block 1 Fn.vfprintf.b1 v (pushed vf) s) ∧ Prepared vf v := by
    rw [Thread.blockStep_enter Vfprintf.lookup,Fn.vfprintf.b0_eval]; dsimp only
    simp only [image_code,writable_memStore_iff]
    erw [ite_eq_left (room.write 1 (by decide)),ite_eq_left (room.write 2 (by decide)),
      ite_eq_left (room.write 3 (by decide)),ite_eq_left (room.write 4 (by decide)),
      ite_eq_left (room.write 5 (by decide)),ite_eq_left (room.write 6 (by decide)),ite_eq_left (room.write 49 (by decide))]
    exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,by change vf.rsp-368=vf.rsp-408+40; bv_omega,
      by change vf.rsp-344=vf.rsp-408+64; bv_omega,rfl,rfl⟩⟩
  obtain ⟨v,first,ready⟩ := front
  have firstDF := snLocalDF (b:=0) (body:=Fn.vfprintf.b0) first rfl
  obtain ⟨inner,child,mem,call⟩ := dryCall facts.room ready s
  have childDF := snCalledDF call rfl lookupCore (target:=Fn.printf_core.b0 place_printf_core) rfl
  have lead := StepsLe.blockAt Vfprintf.lookup first (n:=13) (by decide)
  have arrived : Arrived vf inner 2 dryPC := by
    have ent : Thread.enterFn image "printf_core" inner.args inner.mem (Vfprintf.frame 2 dryPC::s)=some
        ((Print.block 0 Fn.printf_core.b0 inner.args inner.mem).withStack (Vfprintf.frame 2 dryPC::s)) := by
      rw [Thread.enterFn_of_func lookupCore]; rfl
    have step := call; rw [ent] at step
    refine ⟨s,_,_,25,?_,ent,lead.trans (StepsLe.blockAt Vfprintf.lookup step (n:=12) (by decide))⟩
    rw [Thread.enterFn_of_func Vfprintf.lookup]; rfl
  obtain ⟨out,post,walk⟩ := StepsLe.call (dryWithin (.string c.format)) (c:=inner) Vfprintf.lookup call
    (facts.entry inner child mem arrived)
  have abi := post.1
  have acc : Frame.accepts (some ⟨64,dryPC⟩) out.tag=true := by rw [abi.1,dryGuard facts.room child mem]; decide
  have back := walk (Vfprintf.block 2 Fn.vfprintf.b2 out.values out.store s) acc (by rw [Thread.enter_of_func Vfprintf.lookup]; rfl)
  obtain ⟨w,test,live⟩ := dryResult (m:=out.store) (child.live abi) s
  have zero : word out.values 0=0 := post.2.1
  rw [zero] at test
  change (Vfprintf.block 2 Fn.vfprintf.b2 out.values out.store s).blockStep image=.next (Vfprintf.block 3 Fn.vfprintf.b3 w out.store s) at test
  have df := (snLocalDF test rfl).trans (post.2.2.1.trans (childDF.trans firstDF))
  exact ⟨out,inner,w,child,mem,post,live,df,((lead.trans back).trans (StepsLe.blockAt Vfprintf.lookup test (n:=2) (by decide))).mono (by change 13+(12+(1244+1))+2≤1272; decide)⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print
