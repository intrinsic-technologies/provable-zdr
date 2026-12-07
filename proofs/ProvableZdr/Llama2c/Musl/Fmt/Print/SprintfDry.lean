import ProvableZdr.Llama2c.Musl.Fmt.Print.SprintfDryRoom
import ProvableZdr.Llama2c.Musl.Fmt.Print.Dry
import ProvableZdr.Llama2c.Musl.Stdio.VfprintfPhase

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio Stdio.Formats

theorem vfDryLower {v : Call} {B} (sp : v.rsp=B+808#64) (fr : Region v.mem B 1328) :
    KeptBytes v.mem (Vfprintf.dryMem v) [(B,808)] := by
  apply (KeptBytes.refl v.mem _).absorb (Vfprintf.dryFrame v)
  intro w hw
  obtain ⟨a,at_,lo,hi,nz⟩ := vfDryRange sp hw
  have off := toNat_add_ofNat fr.low (by omega : a<1328)
  refine ⟨(B,808),by simp,?_,?_,by have := fr.low; dsimp; omega⟩
  all_goals dsimp only; rw [at_,off] <;> omega

/-- The public entry and actual wrapper construction discharge the
entire NULL pass for all three string formats. -/
theorem sprintfDryFacts {c : PrintCall} {d vf} (h : SprintfEntry c) (save : SprintfChild c.toCall (stringBase c) d)
    (child : SnFileChild d (stringBase c) (stringFileZero (stringStartMem d) (stringFile (stringBase c)) 29) vf) :
    Vfprintf.DryFacts (drySpec (.string c.format)) id vf := by
  let B := stringBase c
  obtain ⟨fr,sp⟩ := h.geometry
  have setup : KeptBytes c.mem vf.mem [output c,scratch c] := by rw [child.memory]; exact sprintfHeaderFootprint h save
  have outer : Region vf.mem B 1328 := fr.ofSpace setup.space
  have top : c.rsp.toNat=B.toNat+1320 := by rw [sp]; exact toNat_add_ofNat fr.low (show 1320<1328 by decide)
  have aligned : B.toNat%16=0 := by have := h.alignment; omega
  have room := vfDryRoom child.sp (child.va.trans save.va) outer aligned
  refine ⟨room,?_,fun _ _ _ _ _ done_ => done_.1⟩
  intro inner core mem _
  change (drySpec (.string c.format)).pre inner inner.args inner.mem
  have footprint := vfDryLower child.sp outer
  rw [←mem] at footprint
  have state : KeptBytes c.mem inner.mem [output c,scratch c] :=
    setup.extend footprint (a:=B) (n:=1320) (by simp [B,stringBase,scratch,sprintfFrame]) (Nat.le_refl _)
      (by change (stringBase c).toNat+808≤(stringBase c).toNat+1320; omega) (by have := fr.low; change (stringBase c).toNat+1320≤_; omega)
  have low : inner.rsp=B+392#64 := by rw [core.sp]; unfold Vfprintf.coreSlot Vfprintf.base; rw [child.sp]; bv_omega
  have base : coreBase inner=B+64#64 := by unfold coreBase; rw [low]; bv_omega
  have pc := Vfprintf.dryGuard room core mem
  have frame : Region inner.mem (coreBase inner) 336 := by rw [base]; exact (fr.ofSpace state.space).sub 64 336 (by decide) (by decide)
  have small : B.toNat+1320≤Memory.userLimit := by have := outer.low; omega
  have off : (coreBase inner).toNat=B.toNat+64 := by rw [base]; exact toNat_add_ofNat outer.low (show 64<1328 by decide)
  have clip {m p n} (away : Apart m p n B 1320) : Apart m p n (coreBase inner) 328 :=
    away.sub small (by omega) (by omega)
  have fmt : word inner.args 6=word c.args 6 := core.format.trans (child.fmt.trans save.format)
  have text := h.format.afterSetup state
  have sep : Apart inner.mem (word c.args 6) (c.format.template.length+1) (coreBase inner) 328 :=
    Apart.of_space' state.space (clip h.format.frameApart)
  have t := sprintfKeptTable state (h.tables (stateWord .pointer) (by simp))
  have tab : DryTable inner (coreBase inner) .pointer := ⟨⟨t.readable,t.load,by
    intro w hw; obtain rfl := List.mem_singleton.mp hw; exact clip (t.apart _ (List.mem_singleton_self _))⟩⟩
  refine ⟨⟨rfl,rfl⟩,⟨?_,pc ▸ (by decide : Vfprintf.dryPC.toNat<Memory.userLimit)⟩,core.file,frame,?_,?_⟩
  · rw [low]; exact (fr.ofSpace state.space).readAt 392 8 (by decide) (by decide)
  · rw [fmt]; exact ⟨text,sep⟩
  · cases c.format <;> exact tab

theorem sprintfDryPass {c : PrintCall} {d vf} (h : SprintfEntry c) (save : SprintfChild c.toCall (stringBase c) d)
    (child : SnFileChild d (stringBase c) (stringFileZero (stringStartMem d) (stringFile (stringBase c)) 29) vf)
    (s : List (Frame KernelData)) :
    ∃ out inner w, Vfprintf.CoreChild vf inner 0 ∧ inner.mem=Vfprintf.dryMem vf ∧ DryResult inner (coreBase inner) out ∧
      Vfprintf.Live vf w ∧ StepsLe image 1272 (vfEntry vf s) (Vfprintf.block 3 Fn.vfprintf.b3 w out.store s) := by
  obtain ⟨t,out,inner,w,ent,core,mem,_,post,live,path⟩ :=
    Vfprintf.dryPhase (dryWithin (.string c.format)) (sprintfDryFacts h save child) s
  have start : t=vfEntry vf s := by
    rw [Thread.enterFn_of_func Vfprintf.lookup,Thread.enter_of_func Vfprintf.lookup] at ent
    exact (Option.some.inj ent).symm
  have zero : word out.values 0=0 := post.2.1
  rw [start,zero] at path
  exact ⟨out,inner,w,core,mem,post,live,path⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print
