import ProvableZdr.Llama2c.Musl.Stdio.FgetsLine

namespace ProvableZdr.Llama2c.Musl.Stdio.Fgets
open X86 X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

/-- Both caller prompt lines use this specification, including either line
being empty. Its relation retains the actual refill and destination stores. -/
def promptSpec (body : List UInt8) : CallsSpec true where
  Ctx := Prompt
  pre a v m := match body with
    | [] => blankSpec.pre a v m
    | h::tail => lineSpec.pre ⟨a,h,tail⟩ v m
  post a o rs := match body with
    | [] => blankSpec.post a o rs
    | h::tail => lineSpec.post ⟨a,h,tail⟩ o rs

theorem prompt_contract (body : List UInt8) : SatisfiesCalls image "fgets" (promptSpec body) := by
  intro limit
  cases body with
  | nil => exact ⟨166,blank_budget limit⟩
  | cons h tail =>
    refine ⟨6876,?_⟩
    intro a v m _ pre s
    exact line_budget limit ⟨a,h,tail⟩ v m (Nat.zero_le _) pre s

theorem prompt_bytes {a : Prompt} {body o rs} (post : (promptSpec body).post a o rs) :
    a.caller.Returns o ∧ word o.values 0 = dest a.caller ∧
    ∀ i (hi : i < (body++[10,0]).length),
      memLoad o.store (dest a.caller+BitVec.ofNat 64 i) 8 = (body++[10,0])[i].toBitVec := by
  cases body with
  | nil =>
    obtain ⟨abi,rc,lf,term,_⟩ := post
    refine ⟨abi,rc,?_⟩
    intro i hi; cases i with
    | zero => simpa using lf
    | succ i =>
      have z : i = 0 := by simp at hi; omega
      subst i; exact term
  | cons h tail =>
    obtain ⟨inner,out,child,returned,result⟩ := post
    refine ⟨result.abi,result.value,?_⟩
    intro i hi
    cases i with
    | zero => simpa using result.byte
    | succ i =>
      have bound : i ≤ tail.length+1 := by simp at hi; omega
      by_cases within : i < (tail++[10]).length
      · have data := result.body i within
        rw [show dest a.caller+BitVec.ofNat 64 (i+1) = dest a.caller+1+BitVec.ofNat 64 i by
          rw [BitVec.ofNat_add]; bv_omega]
        have hbyte := List.getElem_append_left (as:=tail++[10]) (bs:=[0]) (h':=by simp; omega) within
        simpa only [List.cons_append,List.getElem_cons_succ,List.append_assoc,List.nil_append] using
          data.trans (congrArg UInt8.toBitVec hbyte.symm)
      · have last : i = tail.length+1 := by simp at within; omega
        subst i
        have endPtr : (nul tail.length).ptr a.caller = dest a.caller+BitVec.ofNat 64 (tail.length+1+1) := rfl
        have term := endPtr ▸ result.term
        simpa using term

/-- A blank line also leaves a drained FILE window, so the next prompt or
the marker can start with the same public reader precondition. -/
theorem blank_drained {a : Prompt} {o rs} (post : blankSpec.post a o rs)
    (pre : blankSpec.pre a a.caller.args a.caller.mem)
    (room : LineRoom a.caller a.caller.mem)
    (apart : ∀ inner, Child a.caller inner → Apart inner.mem ReadLine.buffer 1024 (Uflow.slot inner 9) 1) :
    field o.store stdin 8 64 = field o.store stdin 16 64 := by
  obtain ⟨_,_,_,_,inner,out,child,returned,kept⟩ := post
  have ready := (pre.2.2.2.2 inner child).ready
  have g := room.ofSpace (child.space ready returned)
  obtain ⟨pos,last,_⟩ := returned.buffered ready (id:=a.id) (tty:=a.tty) (sp:=a.space) (body:=[]) (tail:=a.suffix)
    rfl (apart inner child)
  have frame : KeptBytes out.store o.store (sliceRanges a.caller [headDst,dstByte 1]) := by
    have eq : sliceRanges a.caller [headDst,dstByte 1] = blankBytes a.caller := by
      change [((dest a.caller)+0,1),((dest a.caller)+1,1)]=_
      rw [show dest a.caller+(0 : Ptr)=dest a.caller by bv_omega]; rfl
    exact eq ▸ kept
  have retained (loc : Slice) (ok : loc.valid) (file : loc.area = .file) (len : loc.len=8) :=
    g.load frame ok (bits:=64) len (fun b hb => by
      rcases List.mem_cons.mp hb with rfl|hb
      · exact ⟨by decide,.inl (by rw [file]; decide)⟩
      · obtain rfl := List.mem_singleton.mp hb; exact ⟨by decide,.inl (by rw [file]; decide)⟩)
  exact ((retained cursorPos (by decide) rfl rfl).trans pos).trans ((retained cursorEnd (by decide) rfl rfl).trans last).symm

def OutputApart (a : Prompt) (files : List OpenFileSlot) : List UInt8 → Prop
  | [] => StackApart a.caller.mem files (blankBytes a.caller)
  | _::tail => LineRetained a.caller a.caller.mem files tail.length

/-- A successful fitting prompt advances the tty phase and leaves stdin
drained at the FILE boundary used by the next public call. -/
theorem prompt_state {a : Prompt} {body o rs s H files old new}
    (post : (promptSpec body).post a o rs) (pre : (promptSpec body).pre a a.caller.args a.caller.mem)
    (inv : StdioInv s (FileHeap.owns H) files old a.caller.mem) (id : a.id = s.pty)
    (step : ReadLine.PromptStep s old new body) (room : LineRoom a.caller a.caller.mem)
    (stack : StackApart a.caller.mem files (StackWords.ranges a.caller (allSpills a.caller)))
    (dst : OutputApart a files body) (layout : ∀ inner, Child a.caller inner →
      Apart inner.mem ReadLine.buffer 1024 (Uflow.slot inner 9) 1 ∧ Uflow.Retained inner files ∧
      ∀ v m, Uflow.AfterToread inner v m → ∀ reader, Uflow.Reader inner m reader → (a.op body).Retained reader files) :
    StdioInv s (FileHeap.owns H) files new o.store ∧ field o.store stdin 8 64 = field o.store stdin 16 64 := by
  have advance : Uflow.Transition s (a.op body) old new := by
    unfold Prompt.op; rw [id]; exact .line _ _ _ step
  cases body with
  | nil => exact ⟨blank_preserve post pre inv advance stack dst (fun i ch => (layout i ch).2),
      blank_drained post pre room (fun i ch => (layout i ch).1)⟩
  | cons h t =>
    have raw : lineSpec.post ⟨a,h,t⟩ o rs := post
    obtain ⟨_,_,_,_,result⟩ := raw
    exact ⟨line_preserve (a:=⟨a,h,t⟩) post pre inv advance stack dst (fun i ch => (layout i ch).2),
      result.pos.trans result.last.symm⟩

theorem systemStep (s : Session) : ReadLine.PromptStep s (.system 0) (.user 0) s.systemLine := by
  simpa using (ReadLine.PromptStep.system (s:=s) 0)

theorem userStep (s : Session) : ReadLine.PromptStep s (.user 0) .marker s.userLine := by
  simpa using (ReadLine.PromptStep.user (s:=s) 0)

end ProvableZdr.Llama2c.Musl.Stdio.Fgets
