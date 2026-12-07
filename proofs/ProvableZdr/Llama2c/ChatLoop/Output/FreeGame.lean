import ProvableZdr.Llama2c.ChatLoop.Output.Epilogue
import ProvableZdr.Llama2c.ChatLoop.Output.NewlineGame

namespace ProvableZdr.Llama2c.ChatLoop.Output.Epilogue
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Mallocng Musl.Stdio
open Alloc (sp)

noncomputable abbrev freeBudget (rule : KernelState × Decision → Prop) := 1+callsBudget Img.image "__libc_free" (freeSpec rule) 0

/-- At the end of chat the checked public free tail-call returns straight
    to chat's caller. Its exact allocator postcondition and ordered replies
    are available to the continuation at the original return instruction. -/
theorem freeGame {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {acc : List α}
    {c v m tokens E H tp keep rule} (A : HeapContracts Img.image rule) (cover : HeapRuleAt (some tid) rule) (st : List (Frame KernelData))
    (stack : word v 4=sp c) (controls : savedControls v=savedControls c.args)
    (room : Musl.Fmt.Region m (sp c) 2384) (saves : Saved c m) (array : memLoad m (sp c+8) 64=tokens)
    (task : CallsTaskEntry m tid) (live : tokens=0 ∨ ∃ n, (tokens,n)∈H.allocs)
    (heap : ∀ a, Tail c a v m tokens → HeapPre ⟨a,E,H,tp,keep⟩ a.args a.mem freeScratch none)
    (next : ∀ a o rs u, Tail c a v m tokens → ReturnThread Img.image st o u → c.Returns o →
      (freeSpec rule).post ⟨a,E,H,tp,keep⟩ o rs → Q (acc++callsObserved obs rs) u) :
    CallsSegment L tid obs Q (freeBudget rule+9) acc (Newline.finish v m st) := by
  obtain ⟨a,tail,go⟩ := toFree stack controls room saves array st
  let key : HeapCall := ⟨a,E,H,tp,keep⟩
  have current : CallsTaskEntry a.mem tid := tail.mem ▸ task
  have pre : (freeSpec rule).pre key a.args a.mem := ⟨heap a tail,tail.arg ▸ live,current.current ▸ cover⟩
  obtain ⟨u,start,body⟩ := FileHeap.publicBudget true (A.free.budget 0) key _ _ (Nat.le_refl 0) pre st
  obtain ⟨j,cap,path⟩ := go u start
  have game_ := body K L tid current.current current.alone α obs acc
  apply (CallsInvariant.steps (fun loc => loc "chat" _ 47 _ ForwardSite.lookup rfl) path
    (Calls.mapEnd game_ (Q:=Q) ?_)).mono (by unfold freeBudget; omega)
  intro observed t endpoint
  rcases endpoint.returnOrStop with ⟨o,rs,ret,post,rfl⟩|⟨_,_,stop,_⟩
  · have result : a.Returns o := by obtain ⟨_,_,hp,_,_⟩ := post; exact hp.returns
    exact next a o rs t tail ret (tail.returned result) post
  · exact stop.elim

end ProvableZdr.Llama2c.ChatLoop.Output.Epilogue
