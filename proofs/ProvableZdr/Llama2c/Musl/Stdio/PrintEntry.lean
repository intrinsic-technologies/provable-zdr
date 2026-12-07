import ProvableZdr.Llama2c.Musl.Stdio.PrintStack

namespace ProvableZdr.Llama2c.Musl.Stdio.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

noncomputable abbrev ir (x : Bool) := if x then Fn.fprintf.ir place_fprintf else Fn.printf.ir place_printf

set_option maxRecDepth 8192 in
theorem lookup (x : Bool) : image.func (name x)=some (ir x) := by
  cases x
  · exact Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.printf.fn,place_printf⟩)
      (i:=entries.findIdx (fun e => e.fn.name=="printf")) rfl
  · exact Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.fprintf.fn,place_fprintf⟩)
      (i:=entries.findIdx (fun e => e.fn.name=="fprintf")) rfl

noncomputable abbrev block (x : Bool) (i : Nat) (p f : Placement → Body KernelData) (v : Regs) (m : KernelData)
    (s : List (Frame KernelData)) : Thread KernelData :=
  ⟨name x,i,0,⟨v,if x then f place_fprintf else p place_printf,m⟩,s⟩

noncomputable abbrev startBlock (x : Bool) := block x 0 Fn.printf.b0 Fn.fprintf.b0
noncomputable abbrev callBlock (x : Bool) := block x 2 Fn.printf.b2 Fn.fprintf.b2
noncomputable abbrev retBlock (x : Bool) := block x 3 Fn.printf.b3 Fn.fprintf.b3

/-- The release integer and pointer varargs skip the eight XMM spills.
printf saves RSI through R9, and fprintf saves RDX through R9. -/
theorem enter {c} (h : Entry c) (x : Bool) (s : List (Frame KernelData)) :
    ∃ t w, Thread.enterFn image (name x) c.args c.mem s=some t ∧ StepsLe image 8 t (callBlock x w (pushed c x) s) ∧ Live c w := by
  have start : Thread.enterFn image (name x) c.args c.mem s=some (startBlock x c.args c.mem s) := by
    rw [Thread.enterFn_of_func (lookup x)]; cases x <;> rfl
  have al : (Value.get 64 c.args[0]).setWidth 8=0 := h.integerArgs
  have step : ∃ w, (startBlock x c.args c.mem s).blockStep image=.next (callBlock x w (pushed c x) s) ∧ Live c w := by
    cases x
    all_goals rw [Thread.blockStep_enter (lookup _)]
    all_goals simp only [Bool.false_eq_true,↓reduceIte]
    · rw [Fn.printf.b0_eval]
      dsimp only
      simp only [image_code,writable_memStore_iff]
      erw [ite_eq_left (h.room.write 22 (by decide)),ite_eq_left (h.room.write 21 (by decide)),ite_eq_left (h.room.write 20 (by decide)),
        ite_eq_left (h.room.write 19 (by decide)),ite_eq_left (h.room.write 18 (by decide))]
      rw [al]; change ∃ w, Thread.transfer _ _ _ _ (.jump _)=_ ∧ _
      simp only [Thread.transfer_jump_local,Thread.enter_of_func (lookup false),ir,Bool.false_eq_true,↓reduceIte,
        Fn.printf.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
      exact ⟨_,rfl,⟨rfl,rfl,rfl,CalleeSavedKept.refl _⟩⟩
    · rw [Fn.fprintf.b0_eval]
      dsimp only
      simp only [image_code,writable_memStore_iff]
      erw [ite_eq_left (h.room.write 21 (by decide)),ite_eq_left (h.room.write 20 (by decide)),ite_eq_left (h.room.write 19 (by decide)),
        ite_eq_left (h.room.write 18 (by decide))]
      rw [al]; change ∃ w, Thread.transfer _ _ _ _ (.jump _)=_ ∧ _
      simp only [Thread.transfer_jump_local,Thread.enter_of_func (lookup true),ir,↓reduceIte,
        Fn.fprintf.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
      exact ⟨_,rfl,⟨rfl,rfl,rfl,CalleeSavedKept.refl _⟩⟩
  obtain ⟨w,go,live⟩ := step
  refine ⟨_,w,start,StepsLe.blockAt (lookup x) go ?_,live⟩
  cases x <;> decide

end ProvableZdr.Llama2c.Musl.Stdio.Print
