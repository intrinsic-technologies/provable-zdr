import ProvableZdr.Llama2c.Musl.Stdio.ReadFileKernelFrame
import ProvableZdr.Llama2c.Musl.Stdio.InvMemory

namespace ProvableZdr.Llama2c.Musl.Stdio.ReadFile
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img ReadRequest StackWords

theorem Data.positiveBound {c k buf size pages raw out} {f : ReadFileVector.File c k}
    (d : Data f buf size pages raw out) (pos : 0<raw.toInt) : raw.toNat ≤ requested c := by
  cases d with
  | error e => cases e <;> contradiction
  | copied n mid bound _ _ _ _ _ => exact Nat.le_trans (Nat.mod_le n _) bound

theorem Scratch.activeSubset {c buf m v scalar} (h : Scratch c buf) (a : Across c buf m)
    (sp : word v 4=c.rsp-56) (fs : word v 53=word c.args 53) :
    ∀ w ∈ ReadReply.activeRanges scalar v m, w ∈ scratchRanges c buf := by
  intro w hw
  unfold ReadReply.activeRanges at hw
  split at hw
  · unfold ReadReply.normalizerRanges at hw
    rw [h.errnoSlot a sp fs,spillSlot sp] at hw
    exact hw
  · rw [spillSlot sp] at hw; obtain rfl := List.mem_singleton.mp hw; exact List.mem_cons_self

/-- The read callback's saved register slots, FILE buffer and destination
are separate from FILE metadata. The TLS errno word also stays outside
the FILE on an error return. -/
abbrev ScratchApart (c : Call) (buf : Ptr) :=
  ∀ w ∈ scratchRanges c buf, Apart c.mem w.1 w.2 (word c.args 7) fileBytes

set_option maxRecDepth 6000 in
private theorem streamFrom {a start o rs kind}
    (prior : TimersExpired (prepared a.caller a.buf) start)
    (p : PostFrom a start o rs) (r : TimerReady a)
    (rep : FileRep a.caller.mem (word a.caller.args 7) kind) (regular : kind=.checkpoint ∨ kind=.tokenizer)
    (extra : ScratchApart a.caller a.buf) : FileRep o.store (word a.caller.args 7) kind := by
  let c := a.caller
  let fp := word c.args 7
  have view := (timerPostMemory (o := o) ⟨start,o,prior,p,.refl _,rfl⟩ r).1
  obtain ⟨_,_,before,_,tid,raw,out,m,v,file,_,cur,inc,_,_,_,_,data,back,actual⟩ := p
  have across := Across.of_dataAfter prior inc cur data back
  have old (off bits : Nat) (nz : 0<bits/8) (limit : off+bits/8≤232) : field m fp off bits=field c.mem fp off bits :=
    across.field r.layout r.input off bits limit nz
  have buf : a.buf=kind.buffer fp := r.input.buffer.symm.trans rep.buf
  have cap : kind.capacity=1024 := by rcases regular with rfl|rfl <;> rfl
  have kept {W : List Range} (fr : KeptBytes m o.store W) (off bits : Nat) (nz : 0<bits/8) (limit : off+bits/8≤232)
      (away : ∀ w ∈ W, Apart c.mem (fp+BitVec.ofNat 64 off) (bits/8) w.1 w.2) :
      field o.store fp off bits=field c.mem fp off bits :=
    (fr.load (r.input.file.readAt off _ limit nz).1 (fun w hw => Apart.of_space' across.space (away w hw))).trans
      (old off bits nz limit)
  have against {addr len} (h : Apart c.mem addr len fp 232) (i bits : Nat) (nz : 0<bits/8) (hi : i+bits/8≤232) :=
    (r.input.file.apartFrame h i _ hi nz).symm
  obtain ⟨ax,sp,fs,actions⟩ := actual
  by_cases pos : 0<raw.toInt
  · rw [ite_eq_left pos] at actions; unfold Positive at actions
    split at actions
    · have fr : KeptBytes m o.store [(linkSlot c,8)] := by
        rw [actions.2]; change KeptBytes m _ [(slot c (8 : EpilogueSlot),8)]; rw [←spillSlot sp]; exact KeptBytes.store _ _ _
      have stable (off bits : Nat) (nz : 0<bits/8) (hi : off+bits/8≤232) := kept fr off bits nz hi (fun w hw => by
        obtain rfl := List.mem_singleton.mp hw; exact against (r.layout.stackFile 8) _ _ nz hi)
      apply rep.ofFieldsWithFlags view
      · rw [stable 0 32 (by decide) (by decide)]; exact rep.flags
      · intro off bits bd; exact stable off bits bd.2.1 bd.2.2
    · rename_i more
      have fr : KeptBytes m o.store (fillWrites c) := by rw [actions.2.1]; exact fillFrame sp
      have stable (off bits : Nat) (nz : 0<bits/8) (hi : off+bits/8≤232) (outside : off+bits/8≤8 ∨ 24≤off) :=
        kept fr off bits nz hi (fun w hw => by
          simp only [fillWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
          rcases hw with rfl|rfl|rfl|rfl
          · exact against (r.layout.stackFile 8) _ _ nz hi
          · exact r.input.file.apartAt _ _ 8 16 hi (by decide) nz (by decide) outside
          · exact r.input.file.apartAt _ _ 8 8 hi (by decide) nz (by decide) (by omega)
          · exact against r.layout.lastFile _ _ nz hi)
      apply rep.ofReadWindow view
      · rw [stable 0 32 (by decide) (by decide) (by decide)]; exact rep.flags
      · change ReadBounds (kind.buffer fp) (memLoad o.store (fp+8) 64) (memLoad o.store (fp+16) 64) kind.capacity
        rw [actions.2.2.1,actions.2.2.2.1,←buf,cap]
        have limit : a.buf.toNat+1024≤Memory.userLimit := by rw [buf,←cap]; exact rep.bufLow
        have bounds := ReadReply.refill_bounds a.buf (word v 0) (word c.args 2-1) limit (Nat.lt_of_not_ge more)
          (ax ▸ data.positiveBound pos)
        exact .inr ⟨by rw [bounds.1]; omega,bounds.2.2.1,bounds.2.2.2⟩
      · intro output; rcases regular with rfl|rfl <;> rcases output with z|z <;> contradiction
      · intro off bits bd; exact stable _ _ bd.2.1 bd.2.2 (.inr bd.1)
  · rw [ite_eq_right pos] at actions
    have fr := actions.2.2.1
    have stable (off bits : Nat) (nz : 0<bits/8) (hi : off+bits/8≤232) (outside : 4≤off) :=
      kept fr off bits nz hi (fun w hw => by
        rcases List.mem_append.mp hw with active|flag
        · exact against (extra w (r.scratch.activeSubset across sp fs w active)) _ _ nz hi
        · obtain rfl := List.mem_singleton.mp flag
          simpa using r.input.file.apartAt off _ 0 4 hi (by decide) nz (by decide) (.inr outside))
    apply rep.ofFieldsWithFlags view
    · have orig : memLoad m fp 32=field c.mem fp 0 32 := by simpa [field] using old 0 32 (by decide) (by decide)
      have mark := actions.2.1
      change memLoad o.store fp 32 = memLoad m fp 32 ||| (if decide (Musl.ErrorResult (word v 0)) then 32 else 16) at mark
      have atZero : field o.store fp 0 32=memLoad o.store fp 32 := by simp [field]
      rw [atZero,mark,orig,BitVec.and_or_distrib_right]
      split <;> simpa only [show ((32 : BitVec 32) &&& ~~~48)=0#32 by decide,
        show ((16 : BitVec 32) &&& ~~~48)=0#32 by decide,BitVec.or_zero] using rep.flags
    · intro off bits bd; exact stable _ _ bd.2.1 bd.2.2 (by omega)

theorem Post.stream {a o rs kind} (p : Post a o rs) (r : Ready a)
    (rep : FileRep a.caller.mem (word a.caller.args 7) kind) (regular : kind=.checkpoint ∨ kind=.tokenizer)
    (extra : ScratchApart a.caller a.buf) : FileRep o.store (word a.caller.args 7) kind :=
  streamFrom (.refl _) p ⟨r.input,r.layout,r.scratch,r.ret,r.quiet,r.handler⟩ rep regular extra

theorem timerPostStream {a o rs kind} (p : timerSpec.post a o rs) (r : TimerReady a)
    (rep : FileRep a.caller.mem (word a.caller.args 7) kind) (regular : kind=.checkpoint ∨ kind=.tokenizer)
    (extra : ScratchApart a.caller a.buf) : FileRep o.store (word a.caller.args 7) kind := by
  obtain ⟨start,nominal,prior,core,finalTimes,_⟩ := p
  have nominalFile := streamFrom prior core r rep regular extra
  apply nominalFile.ofFields (congrArg (·.getD {}) finalTimes.memory.1)
  intro off bits _
  exact Musl.memLoad_of_memory finalTimes.memory.1 finalTimes.memory.2.1 _ _

end ProvableZdr.Llama2c.Musl.Stdio.ReadFile
