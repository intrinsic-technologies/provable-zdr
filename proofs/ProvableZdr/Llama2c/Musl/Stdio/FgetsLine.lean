import ProvableZdr.Llama2c.Musl.Stdio.FgetsBlank
import ProvableZdr.Llama2c.Musl.Stdio.FgetsLineReturn

namespace ProvableZdr.Llama2c.Musl.Stdio.Fgets
open X86 X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

structure Nonempty extends Prompt where
  head : UInt8
  tail : List UInt8

abbrev Nonempty.input (a : Nonempty) := a.op (a.head::a.tail)

def lineSpec : CallsSpec true where
  Ctx := Nonempty
  pre a v m := a.caller.Holds v m ∧ Entry a.caller ∧ a.caller.Returnable ∧ LineRoom a.caller m ∧
    v[22].get 1 = 0 ∧ Spec.Llama2c.PromptOk (a.head::a.tail) ∧ ∀ inner, Child a.caller inner →
      Resume a.caller a.input inner ∧ Apart inner.mem ReadLine.buffer 1024 (Uflow.slot inner 9) 1
  post a o rs := ∃ inner out, Child a.caller inner ∧ Uflow.Post ⟨inner,a.input⟩ out rs ∧
    LineResult a.caller a.head a.tail out.store o

/-- Public fgets on either nonempty release prompt, including a 510-byte
body. It returns the caller's buffer with the body, LF and a terminator. -/
theorem line_budget : ∀ limit, CallsBudgetAt image "fgets" lineSpec limit 6876 := by
  apply singleRefill lineSpec 6735
  rintro a _ _ ⟨⟨rfl,rfl⟩,entry,ret,room,df,ok,h⟩
  have bound := ok.1
  change a.tail.length+1 ≤ 510 at bound
  refine ⟨a.caller,a.input,⟨rfl,rfl⟩,entry,?_⟩
  intro inner child direction
  obtain ⟨resume,apart⟩ := h inner child
  refine ⟨resume.ready,?_⟩
  intro out rs post
  obtain ⟨frame,saved,pos,len⟩ := child.restore entry ret resume post
  have window := windowOfUflow post resume.ready (id:=a.id) (tty:=a.tty) (sp:=a.space) (head:=a.head)
    (tail:=a.tail) (suffix:=a.suffix) rfl apart (by omega)
  have keptDF := post.2.2.1.trans direction
  obtain ⟨o,path,result⟩ := lineReturn (room.ofSpace (child.space resume.ready post)) frame saved window (by omega)
    ok pos len post.2.1 (keptDF ▸ df)
  exact ⟨o,path.mono (by omega),inner,out,child,post,result⟩

theorem line_contract : SatisfiesCalls image "fgets" lineSpec := fun limit => ⟨6876,line_budget limit⟩

/-- Apart from stdin, every persistent object and process-wide stdio cell
is physically separated from the completed read's user-space writes. -/
structure LineRetained (c : Call) (m : KernelData) (files : List OpenFileSlot) (d : Nat) : Prop where
  cells : ∀ r ∈ Refill.globalWords, ∀ w ∈ lineWrites c d, Apart m r.1 (r.2/8) w.1 w.2
  streams : ∀ p, (p = stdout ∨ p = stderr ∨ ∃ f ∈ files, f.ptr = p) →
    ∀ w ∈ lineWrites c d, Apart m p fileBytes w.1 w.2

theorem LineRetained.ofSpace {c m k files d} (h : LineRetained c k files d) (view : Memory.space m = Memory.space k) :
    LineRetained c m files d := ⟨fun r hr w hw => Apart.of_space' view (h.cells r hr w hw),
      fun p hp w hw => Apart.of_space' view (h.streams p hp w hw)⟩

theorem LineResult.preserve {c h tail k o s H files phase} (res : LineResult c h tail k o)
    (inv : StdioInv s (FileHeap.owns H) files phase k) (g : LineRoom c k) (fits : tail.length ≤ 509)
    (retained : LineRetained c k files tail.length) : StdioInv s (FileHeap.owns H) files phase o.store := by
  have fr := res.frame
  have fieldEq (off bits : Nat) (nz : 0 < bits/8) (size : off+bits/8 ≤ fileBytes)
      (safe : off+bits/8 ≤ 8 ∨ 16 ≤ off) : field o.store stdin off bits = field k stdin off bits := by
    let loc := part .file off (bits/8)
    have valid : loc.valid := ⟨nz,size⟩
    apply g.load (W:=preWrites tail.length++postWrites tail.length) fr valid rfl
    intro b hb
    rcases List.mem_append.mp hb with before|after
    · obtain ⟨good,ne,_⟩ := preValid fits b before; exact ⟨good,.inl (Ne.symm ne)⟩
    · refine ⟨postValid fits b after,?_⟩
      rcases List.mem_cons.mp after with rfl|rest
      · exact .inr safe
      · obtain rfl := List.mem_singleton.mp rest; exact .inl (by intro eq; cases eq)
  have flags := fieldEq 0 32 (by decide) (by decide) (.inl (by decide))
  have drain := res.pos.trans res.last.symm
  have stdinRep : FileRep o.store stdin .stdin := by
    apply inv.staticIn.ofReadWindow fr.space (by rw [flags]; exact inv.staticIn.flags)
    · rw [res.pos,res.last]; right
      change 0x4177e8 ≤ (0x4177e9#64+BitVec.ofNat 64 (tail.length+1)).toNat ∧
        _ ∧ (0x4177e9#64+BitVec.ofNat 64 (tail.length+1)).toNat ≤ 0x417be8
      bv_omega
    · exact fun _ => drain
    · intro off bits bounds; exact fieldEq _ _ bounds.2.1 bounds.2.2 (.inr (by omega))
  obtain ⟨back,eq⟩ := fr.eq
  apply Refill.preserve inv fr.space (by rw [eq]; rfl) (by rw [eq])
  · intro p bits member
    have low : ∀ r ∈ Refill.globalWords, r.1.toNat+r.2/8 ≤ Memory.userLimit := by decide +kernel
    exact fr.load (low _ member) (retained.cells _ member)
  · intro p kind file off bits size member
    have low := file.readable.1
    have addr := toNat_add_ofNat low (show off < fileBytes by omega)
    apply fr.load (by rw [addr]; omega)
    intro w hw
    exact ((retained.streams p member w hw).symm.sub low (by rw [addr]; omega) (by rw [addr]; omega)).symm
  · exact stdinRep
  · exact inv.phaseValid
  · rw [eq]; exact inv.queue
  · rw [flags]; exact inv.eofFlag
  · exact fun _ => drain
  · rw [eq]; rfl

theorem line_preserve {a o rs s H files old new} (post : lineSpec.post a o rs)
    (pre : lineSpec.pre a a.caller.args a.caller.mem) (inv : StdioInv s (FileHeap.owns H) files old a.caller.mem)
    (advance : Uflow.Transition s a.input old new)
    (stack : StackApart a.caller.mem files (StackWords.ranges a.caller (allSpills a.caller)))
    (retained : LineRetained a.caller a.caller.mem files a.tail.length)
    (nested : ∀ inner, Child a.caller inner → Uflow.Retained inner files ∧
      ∀ v m, Uflow.AfterToread inner v m → ∀ reader, Uflow.Reader inner m reader → a.input.Retained reader files) :
    StdioInv s (FileHeap.owns H) files new o.store := by
  obtain ⟨inner,out,child,returned,result⟩ := post
  obtain ⟨_,_,_,room,_,prompt,h⟩ := pre
  have fresh := (h inner child).1.ready
  have view := child.space fresh returned
  have bound := prompt.1; change a.tail.length+1 ≤ 510 at bound
  obtain ⟨layout,callback⟩ := nested inner child
  exact result.preserve (returned.preserve fresh (child.invariant inv stack) advance layout callback)
    (room.ofSpace view) (by omega) (retained.ofSpace view)

end ProvableZdr.Llama2c.Musl.Stdio.Fgets
