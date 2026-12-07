import ProvableZdr.Llama2c.Musl.Stdio.ReadFileCount

namespace ProvableZdr.Llama2c.Musl.Stdio.ReadFile
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img ReadRequest

abbrev fillWrites (c : Call) : List Range :=
  [(linkSlot c,8),(word c.args 7+8,16),(word c.args 7+8,8),(ReadReply.lastByte c,1)]

theorem fillFrame {c v scalar m buf ending} (sp : word v 4 = c.rsp-56) :
    KeptBytes m (ReadReply.filled c (ReadReply.spilled scalar v m) buf ending) (fillWrites c) := by
  let a := ReadReply.spilled scalar v m
  let b := memStore a (word c.args 7+8) (ending ++ buf)
  let d := memStore b (word c.args 7+8) (buf+1)
  have link : KeptBytes m a [(linkSlot c,8)] := by
    change KeptBytes m a [(StackWords.slot c (8 : EpilogueSlot),8)]
    rw [←spillSlot sp]; exact KeptBytes.store _ _ _
  exact ((link.trans (KeptBytes.store a (word c.args 7+8) (ending ++ buf))).trans
    (KeptBytes.store b (word c.args 7+8) (buf+1))).trans (KeptBytes.store d (ReadReply.lastByte c) (memLoad a buf 8))

theorem Scratch.errnoSlot {c buf m v scalar} (h : Scratch c buf) (a : Across c buf m)
    (sp : word v 4=c.rsp-56) (fs : word v 53=word c.args 53) :
    Musl.errnoSlot (ReadReply.spilled scalar v m) (word v 53)=Musl.errnoSlot (prepared c buf) (word c.args 53) := by
  have spill : KeptBytes m (ReadReply.spilled scalar v m) [(word v 4-8,8)] := KeptBytes.store _ _ _
  unfold Musl.errnoSlot; rw [fs]
  have same := a.load _ 64 h.fs.1 h.fsCopy
  rw [spill.load (n:=64) h.fs.1 (fun r hr => by
    obtain rfl := List.mem_singleton.mp hr; rw [spillSlot sp]; exact Apart.of_space' a.space h.fsLink),same]

noncomputable abbrev userRanges (c : Call) (buf : Ptr) := fillWrites c ++ scratchRanges c buf ++ [(word c.args 7,4)]

theorem Returned.writes {c buf raw v m o} (r : Returned c buf raw v m o) (h : Scratch c buf) (a : Across c buf m) :
    ∃ used, KeptBytes m o.store used ∧ ∀ w ∈ used, w ∈ userRanges c buf := by
  obtain ⟨ax,sp,fs,actions⟩ := r
  by_cases pos : 0<raw.toInt
  · rw [ite_eq_left pos] at actions
    unfold Positive at actions
    split at actions
    · refine ⟨[(linkSlot c,8)],?_,?_⟩
      · rw [actions.2]; change KeptBytes m _ [(StackWords.slot c (8 : EpilogueSlot),8)]
        rw [←spillSlot sp]; exact KeptBytes.store _ _ _
      · intro w hw; obtain rfl := List.mem_singleton.mp hw
        exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
    · refine ⟨fillWrites c,?_,fun w hw => List.mem_append_left _ (List.mem_append_left _ hw)⟩
      rw [actions.2.1]; exact fillFrame sp
  · rw [ite_eq_right pos] at actions
    refine ⟨_,actions.2.2.1,?_⟩
    intro w hw
    rcases List.mem_append.mp hw with active|flag
    · apply List.mem_append_left; apply List.mem_append_right
      unfold ReadReply.activeRanges at active
      split at active
      · unfold ReadReply.normalizerRanges at active
        rw [h.errnoSlot a sp fs,spillSlot sp] at active
        exact active
      · rw [spillSlot sp] at active; obtain rfl := List.mem_singleton.mp active; exact List.mem_cons_self
    · exact List.mem_append_right _ flag

noncomputable abbrev footprint (c : Call) (buf : Ptr) := StackWords.ranges c (spills c buf) ++ kernelWrites c buf ++ userRanges c buf

private theorem memoryFrom {a start o rs} (expired : TimersExpired (prepared a.caller a.buf) start)
    (p : PostFrom a start o rs) (scratch : Scratch a.caller a.buf) :
    Memory.space o.store = Memory.space a.caller.mem ∧
    ∀ ptr n, ptr.toNat+n/8 ≤ Memory.userLimit → (∀ w ∈ footprint a.caller a.buf, Apart a.caller.mem ptr (n/8) w.1 w.2) →
      memLoad o.store ptr n=memLoad a.caller.mem ptr n := by
  obtain ⟨_,_,before,_,tid,raw,out,m,v,file,_,cur,inc,_,_,_,_,data,back,actual⟩ := p
  have across := Across.of_dataAfter expired inc cur data back
  obtain ⟨used,stores,sub⟩ := actual.writes scratch across
  refine ⟨stores.space.trans across.space,?_⟩
  intro ptr n low away
  refine (stores.load low (fun w hw => Apart.of_space' across.space (away w (List.mem_append_right _ (sub w hw))))).trans ?_
  refine (across.load ptr n low (fun w hw => away w (List.mem_append_left _ (List.mem_append_right _ hw)))).trans ?_
  exact (frame a.caller a.buf).load low (fun w hw => away w (List.mem_append_left _ (List.mem_append_left _ hw)))

theorem Post.memory {a o rs} (p : Post a o rs) (ready : Ready a) :
    Memory.space o.store = Memory.space a.caller.mem ∧
    ∀ ptr n, ptr.toNat+n/8 ≤ Memory.userLimit → (∀ w ∈ footprint a.caller a.buf, Apart a.caller.mem ptr (n/8) w.1 w.2) →
      memLoad o.store ptr n=memLoad a.caller.mem ptr n :=
  memoryFrom (.refl _) p ready.scratch

theorem timerPostMemory {a o rs} (p : timerSpec.post a o rs) (ready : TimerReady a) :
    Memory.space o.store = Memory.space a.caller.mem ∧
    ∀ ptr n, ptr.toNat+n/8 ≤ Memory.userLimit → (∀ w ∈ footprint a.caller a.buf, Apart a.caller.mem ptr (n/8) w.1 w.2) →
      memLoad o.store ptr n=memLoad a.caller.mem ptr n := by
  obtain ⟨start, nominal, before, core, after_, _⟩ := p
  obtain ⟨view, load⟩ := memoryFrom before core ready.scratch
  exact ⟨(congrArg (·.getD {}) after_.memory.1).trans view,
    fun ptr n lo away => (Musl.memLoad_of_memory after_.memory.1 after_.memory.2.1 ptr n).trans (load ptr n lo away)⟩

theorem Post.noTimer {a o rs} (p : Post a o rs) (ready : Ready a) : NoArmedTimer o.store := by
  obtain ⟨_,_,before,_,tid,raw,out,m,v,file,_,cur,inc,_,_,_,_,data,back,actual⟩ := p
  have start : NoArmedTimer (prepared a.caller a.buf) := by
    obtain ⟨b,eq⟩ := (frame a.caller a.buf).eq; rw [eq]; exact ready.unarmed
  have end_ := back.noArmedTimer (data.unarmed (inc.noArmedTimer start))
  obtain ⟨_,stores,_⟩ := actual.writes ready.scratch (Across.of_data inc cur data back)
  obtain ⟨b,eq⟩ := stores.eq; rw [eq]; exact end_

end ProvableZdr.Llama2c.Musl.Stdio.ReadFile
