import ProvableZdr.Llama2c.ReadCheckpoint.Frame.Basic
import ProvableZdr.Llama2c.Musl.Stdio.FtellPublic

/-! # `ftell` keeps the caller's frame: it writes only the 24 bytes below the caller's RSP. -/

namespace ProvableZdr.Llama2c.Basic.Frame
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords
open ProvableZdr.Llama2c.Musl.Stdio

theorem ftellFrame {c inner : Call} {k : KernelData}
    (entry : Fflush.Entry c) (ret : c.Returnable) (tail : Ftell.Public.Tail c inner)
    (space : k.currentSpace? = (Ftell.linked inner).currentSpace?)
    (backing : k.backing = (Ftell.linked inner).backing) :
    Survives c.mem k [(c.rsp - 24, 24)] := by
  have k1 := Fflush.pushFrame c
  have k2 := Ftell.linkedFrame inner
  rw [tail.memory] at k2
  have s := (Survives.ofKeptBytes (k1.trans k2)).congr space backing
  apply s.widen
  have r4 := entry.room.read 4
  have r0 := ret.1
  have sp := tail.stack
  replace r4 := r4.1
  replace r0 := r0.1
  simp only [slot, Call.rsp] at r4 r0
  unfold Call.rsp at sp
  intro w hw
  simp only [Ftell.writes, Fflush.spills, Ftell.spills, ranges, slot, List.map, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hw
  refine ⟨_, List.mem_singleton_self _, ?_⟩
  unfold Call.rsp
  have v1 : ((1 : Fflush.Slot) : Nat) = 1 := rfl
  have v2 : ((2 : Fflush.Slot) : Nat) = 2 := rfl
  have v3 : ((3 : Fflush.Slot) : Nat) = 3 := rfl
  have v4 : ((4 : Fflush.Slot) : Nat) = 4 := rfl
  have u1 : ((1 : Ftell.Slot) : Nat) = 1 := rfl
  have u2 : ((2 : Ftell.Slot) : Nat) = 2 := rfl
  simp only [v1, v2, v3, v4, u1, u2, Call.rsp, sp, Memory.userLimit] at r4 r0 hw ⊢
  rcases hw with rfl|rfl|rfl|rfl|rfl <;> bv_omega

theorem ftell_survives {a : Ftell.Activation} {o rs} (h : Ftell.Public.Ready a) (post : Ftell.Public.Post a o rs) :
    Survives a.caller.mem o.store [(a.caller.rsp - 24, 24)] := by
  obtain ⟨_, _, inner, tail, body⟩ := post
  obtain ⟨_, _, _, v, inner2, _, mid, child, seek, mem⟩ := body
  rw [mem]
  apply ftellFrame h.entry h.ret tail
  · exact seek.2.1.trans (congrArg _ child.memory)
  · exact seek.2.2.1.trans (congrArg _ child.memory)

end ProvableZdr.Llama2c.Basic.Frame
