import ProvableZdr.Llama2c.ReadCheckpoint.Frame.Basic
import ProvableZdr.Llama2c.ReadCheckpoint.Fseek.Public

/-! # `fseek` keeps the caller's frame: it writes the 32 bytes below the caller's RSP and the FILE. -/

namespace ProvableZdr.Llama2c.Basic.Frame
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords
open ProvableZdr.Llama2c.Musl.Stdio

theorem fseekFrame {c inner : Call} {mid : KernelData}
    (entry : Fflush.Entry c) (ret : c.Returnable) (tail : ReadCheckpoint.Fseek.Public.Tail c inner)
    (space : mid.currentSpace? = (ReadCheckpoint.Fseek.linked inner).currentSpace?)
    (backing : mid.backing = (ReadCheckpoint.Fseek.linked inner).backing) :
    Survives c.mem (ReadCheckpoint.Fseek.final inner mid) [(c.rsp - 32, 32), (word c.args 7, Musl.Stdio.fileBytes)] := by
  have k1 := Fflush.pushFrame c
  have k2 := ReadCheckpoint.Fseek.linkedFrame inner
  rw [tail.memory] at k2
  have s1 := (Survives.ofKeptBytes (k1.trans k2)).congr space backing
  have hs : Memory.space mid = Memory.space c.mem := (congrArg (·.getD {}) space).trans (k1.trans k2).space
  have k3 := (KeptBytes.store mid (ReadCheckpoint.Fseek.fp inner) (memLoad mid (ReadCheckpoint.Fseek.fp inner) 32 &&& 4294967279)).trans
    (KeptBytes.store (memStore mid (ReadCheckpoint.Fseek.fp inner) (memLoad mid (ReadCheckpoint.Fseek.fp inner) 32 &&& 4294967279))
      (ReadCheckpoint.Fseek.fp inner + 8) (0 : BitVec 128))
  have s := s1.trans hs (Survives.ofKeptBytes k3)
  apply s.widen
  have r4 := (entry.room.read 4).1
  have r0 := ret.1.1
  have rf := entry.file.read.1
  have sp := tail.stack
  have fe := tail.file
  simp only [slot, Call.rsp] at r4 r0
  unfold Call.rsp at sp
  intro w hw
  simp only [ReadCheckpoint.Fseek.writes, Fflush.spills, ranges, slot, List.map, List.cons_append, List.nil_append, List.append_assoc,
    List.mem_cons, List.not_mem_nil, or_false] at hw
  have v1 : ((1 : Fflush.Slot) : Nat) = 1 := rfl
  have v2 : ((2 : Fflush.Slot) : Nat) = 2 := rfl
  have v3 : ((3 : Fflush.Slot) : Nat) = 3 := rfl
  have v4 : ((4 : Fflush.Slot) : Nat) = 4 := rfl
  simp only [v1, v2, v3, v4, Call.rsp, sp, ReadCheckpoint.Fseek.fp, Fflush.fp, fe, Musl.Stdio.fileBytes, Memory.userLimit] at r4 r0 rf hw ⊢
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first
    | (refine ⟨_, List.mem_cons_self, ?_⟩; bv_omega)
    | (refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩; bv_omega)

theorem fseek_survives {a : ReadCheckpoint.Fseek.Activation} {o rs} (h : ReadCheckpoint.Fseek.Public.Ready a) (post : ReadCheckpoint.Fseek.Public.Post a o rs) :
    Survives a.caller.mem o.store [(a.caller.rsp - 32, 32), (word a.caller.args 7, Musl.Stdio.fileBytes)] := by
  obtain ⟨_, _, inner, tail, body⟩ := post
  obtain ⟨_, _, v, inner2, _, mid, child, seek, mem⟩ := body
  rw [mem]
  apply fseekFrame h.entry h.ret tail
  · exact seek.2.1.trans (congrArg _ child.memory)
  · exact seek.2.2.1.trans (congrArg _ child.memory)

end ProvableZdr.Llama2c.Basic.Frame
