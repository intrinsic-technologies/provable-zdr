import ProvableZdr.Llama2c.Musl.Fmt.Print.SprintfOrient
import X86Proofs.VM.Preserve

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Stdio

/-- The register at the next block entry of an ordinary machine step. -/
def SnNextDF (d : Value) : Thread.Outcome KernelData → Prop
  | .next u => ∃ h : 22<u.cursor.size, u.cursor.scope[22]=d
  | _ => True

private theorem enterDF (f : Sym) (b : Nat) (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    {d} (eq : v[22]=d) : SnNextDF d (.ofOption (Thread.enter image f b v m s)) := by
  unfold Thread.enter; split
  · trivial
  · split
    · trivial
    · exact ⟨by change 22<Reg.count; decide,eq⟩

private theorem enterFnDF (f : Sym) (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    {d} (eq : v[22]=d) : SnNextDF d (.ofOption (Thread.enterFn image f v m s)) := by
  unfold Thread.enterFn; split
  · trivial
  · exact enterDF _ _ _ _ _ eq

private theorem enterAtDF (p : BitVec 64) (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    {d} (eq : v[22]=d) : SnNextDF d (.ofOption (Thread.enterAt image p v m s)) := by
  unfold Thread.enterAt; split
  · trivial
  · exact enterFnDF _ _ _ _ eq

private theorem retDF (s : List (Frame KernelData)) (o : Output Value KernelData Reg.count) :
    SnNextDF o.values[22] (Thread.ret image s o) := by
  cases s with
  | nil => trivial
  | cons head tail =>
    cases head with
    | call f b g => rw [Thread.ret_call]; split
                    · exact enterDF _ _ _ _ _ rfl
                    · trivial
    | signal => trivial
    | restorer => simp only [Thread.ret]; split
                  · exact enterAtDF _ _ _ _ rfl
                  · trivial

/-- A vfprintf block whose outgoing SSA edges pass register 22 delivers
the incoming DF to whichever block its ordinary execution reaches. -/
theorem snBlockDF (b : Nat) (body : Placement → Body KernelData) (v : Regs) (m : KernelData)
    (s : List (Frame KernelData)) (passes : Body.passes (2^22) (body place_vfprintf)=true) :
    SnNextDF v[22] ((Vfprintf.block b body v m s).blockStep image) := by
  rw [Thread.blockStep_enter Vfprintf.lookup]
  have prop := Body.passes_eval image.code (body place_vfprintf) passes v m
  generalize he : (body place_vfprintf).eval (dialect image.code) v m=tr at prop ⊢
  cases tr with
  | stuck => trivial
  | returned o => exact (prop 22 (by decide) (by decide) (by decide)) ▸ retDF s o
  | jump loc =>
    obtain ⟨label,args,store⟩ := loc
    cases label <;> try trivial
    all_goals have eq := prop 22 (by first | exact (by decide : 22<Reg.count) | exact (by decide : 22<Reg.count+1)) (by decide) (by decide) (by decide)
    · exact enterDF _ _ _ _ _ eq
    · exact enterFnDF _ _ _ _ eq
    · exact enterAtDF _ _ _ _ (by simpa only [dynArgs,Vector.getElem_pop'] using eq)
    · simp only [Thread.transfer]; split <;> trivial
  | call loc rest =>
    obtain ⟨label,args,store⟩ := loc
    obtain ⟨target,kept,arity,guard⟩ := rest
    cases target <;> cases label <;> try trivial
    all_goals have eq := prop 22 (by first | exact (by decide : 22<Reg.count) | exact (by decide : 22<Reg.count+1)) (by decide) (by decide) (by decide)
    · exact enterDF _ _ _ _ _ eq
    · exact enterFnDF _ _ _ _ eq
    · exact enterAtDF _ _ _ _ (by simpa only [dynArgs,Vector.getElem_pop'] using eq)

theorem snLocalDF {b body v m s i dest w k t}
    (step : (Vfprintf.block b body v m s).blockStep image=.next (Vfprintf.block i dest w k t))
    (passes : Body.passes (2^22) (body place_vfprintf)=true) : w[22]=v[22] := by
  have prop := snBlockDF b body v m s passes
  rw [step] at prop; exact prop.choose_spec

theorem snCalledDF {b body v m s f w k t F target}
    (step : (Vfprintf.block b body v m s).blockStep image=.ofOption (Thread.enterFn image f w k t))
    (passes : Body.passes (2^22) (body place_vfprintf)=true) (lookup : image.func f=some F)
    (entry : F.blocks F.entry=some target) : w[22]=v[22] := by
  have prop := snBlockDF b body v m s passes
  rw [step,Thread.enterFn_of_func lookup,Thread.enter_of_blocks lookup entry] at prop
  exact prop.choose_spec

end ProvableZdr.Llama2c.Musl.Fmt.Print
