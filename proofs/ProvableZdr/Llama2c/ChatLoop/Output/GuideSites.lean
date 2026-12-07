import ProvableZdr.Llama2c.ChatLoop.Output.GuideCost
import ProvableZdr.Llama2c.ChatLoop.Prompt.GuideRead

namespace ProvableZdr.Llama2c.ChatLoop.Output.GuideCost
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio Vfprintf

/-- At the reached guide activation select the orientation of stdout and
    bind the dry and emitting children to its actual vfprintf call. -/
def Ready {K : Knows} {α : Type} (tid : Tid) (obs : KernelState → Decision → List α)
    (Q : List α → Thread KernelData → Prop) (acc : List α) {dry : FnSpec KernelData} (B : dry.Ctx → Nat)
    (p : Call) (s : Session) (H : Mallocng.HeapState) (fs : List OpenFileSlot) (phase : InputPhase)
    (t : Musl.Fmt.Print.StdoutFormat) (keep : KernelData → Prop) (history : HistoryRule) (limit : Nat) :=
  ∀ inner, Print.Arrived p false inner → ∃ first a, Layout (B:=B) first s H fs phase p inner t a keep history limit ∧
    (∀ u rs, Calls.Stopped Img.image tid u → (bufferedSpec B (StdoutCore.spec s t) first).exit a tid u rs → Q (acc++callsObserved obs rs) u) ∧
    (∀ u rs, Nonempty (StoreFaultThread K Img.image tid u) → (bufferedSpec B (StdoutCore.spec s t) first).fault K a tid u rs →
      Q (acc++callsObserved obs rs) u)

private theorem pushed {s H fs phase m p v tag tid} (win : InputWindow s H fs phase m)
    (sep : StackApart m fs [(word v 4-8,8)]) (current : CallsTaskEntry m tid)
    (mem : p=memStore m (word v 4-8) (tag : BitVec 64)) :
    InputWindow s H fs phase p ∧ outputUsed s p≤outputUsed s m ∧ CallsTaskEntry p tid := by
  have fr : KeptBytes m p [(word v 4-8,8)] := mem ▸ KeptBytes.store _ _ _
  obtain ⟨_,eq⟩ := fr.eq
  exact ⟨win.afterWrites fr sep,costOfRoom win.1.budget (fun _ => sep.outputRoom fr win.1),
    current.of_tasks (by rw [eq]) (by rw [eq])⟩

/-- Both post-encode printf sites pass the Assistant literal directly as
    the format. Charge at most eleven bytes on every return to the count load. -/
theorem assistant {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {acc : List α}
    {dry : FnSpec KernelData} {B : dry.Ctx → Nat}
    (scan : SatisfiesWithin Img.image "printf_core" dry B)
    {limit : Nat}
    {v m s H fs phase} (again : Bool) (st : List (Frame KernelData)) (win : InputWindow s H fs phase m)
    (room : Musl.Fmt.Region m (word v 4-232) 232) (sep : StackApart m fs [(word v 4-8,8)]) (current : CallsTaskEntry m tid)
    (keep : KernelData → Prop) (history : HistoryRule)
    (layout : ∀ p, Assistant.Passed again v m p → InputWindow s H fs phase p.mem →
      Ready (K:=K) tid obs Q acc B p s H fs phase .assistant keep history limit)
    (b : Nat) (next : ∀ p o rs, Assistant.Passed again v m p → p.Returns o → o.values[22]=v[22] →
      InputWindow s H fs phase o.store → keep o.store → history.holds rs → outputUsed s o.store≤outputUsed s m+assistantGuide.length →
      CallsTaskEntry o.store tid → CallsSegment L tid obs Q b (acc++callsObserved obs rs) (Assistant.count again o.values o.store st)) :
    CallsSegment L tid obs Q (limit+StdoutCore.budget s .assistant limit+132+b) acc (Assistant.guide again v m st) := by
  obtain ⟨p,⟨j,bound,path⟩,args⟩ := Assistant.toPrint again v m st room
  obtain ⟨window,cost,task⟩ := pushed win sep current args.mem
  obtain ⟨inner,arrived⟩ := Print.arrival args.ready false
  obtain ⟨first,a,geo,stop,fault⟩ := layout p args window inner arrived
  have tail_ := run scan args.ready arrived geo window task (Assistant.printfEntry again p st) b (fun o rs abi df inv live logged charge cur =>
    ⟨_,Assistant.afterPrint args abi st,next p o rs args abi (df.trans args.df) inv live logged
      (Nat.le_trans charge (Nat.add_le_add_right cost _)) cur⟩) stop fault
  have orient : (if first then 107 else 71 : Nat)≤107 := by cases first <;> decide
  apply (CallsInvariant.steps (fun loc => ?_) path tail_).mono (by omega)
  exact loc "chat" _ (Assistant.printLabel again) _ ForwardSite.lookup (by cases again <;> rfl)

/-- The system, first user and later user guides pass their frozen literal
    via %s. Account for the initial push and both stores at the fgets handoff. -/
theorem prompt {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {acc : List α}
    {dry : FnSpec KernelData} {B : dry.Ctx → Nat}
    (scan : SatisfiesWithin Img.image "printf_core" dry B)
    {limit : Nat}
    {v m s H fs phase} (site : Guide.Site) (st : List (Frame KernelData)) (win : InputWindow s H fs phase m)
    (room : Musl.Fmt.Region m (word v 4-232) 232) (sep : StackApart m fs [(word v 4-8,8)]) (task : CallsTaskEntry m tid)
    (keep : KernelData → Prop) (history : HistoryRule)
    (layout : ∀ p, Guide.PrintArgs site v m p → InputWindow s H fs phase p.mem →
      Ready (K:=K) tid obs Q acc B p s H fs phase (.piece site.literal site.bytes) keep history limit)
    (slots : ∀ p o, Guide.PrintArgs site v m p → p.Returns o → keep o.store → Musl.Fmt.Region o.store (word o.values 4-8) 8 ∧
      Musl.Fmt.Region o.store (word o.values 4+16) 8 ∧ StackApart o.store fs (Guide.readWrites site o.values))
    (b : Nat) (next : ∀ p o rs r, Guide.PrintArgs site v m p → p.Returns o → keep o.store → history.holds rs →
      Guide.ReadArgs site o.values o.store r → r.args[22]=v[22] → InputWindow s H fs phase r.mem →
      outputUsed s r.mem≤outputUsed s m+site.bytes.length → CallsTaskEntry r.mem tid →
      CallsSegment L tid obs Q b (acc++callsObserved obs rs) (Guide.reading site r st)) :
    CallsSegment L tid obs Q (limit+StdoutCore.budget s (.piece site.literal site.bytes) limit+139+b) acc (Guide.start site v m st) := by
  have addr : word v 4-232+BitVec.ofNat 64 224=word v 4-8 := by bv_omega
  obtain ⟨p,⟨j,bound,path⟩,args⟩ := Guide.toPrint site v m st (addr ▸ room.sub 224 8 (by decide) (by decide))
  obtain ⟨window,cost,cur⟩ := pushed win sep task args.mem
  have ready := Guide.printReady args room
  obtain ⟨inner,arrived⟩ := Print.arrival ready false
  obtain ⟨first,a,geo,stop,fault⟩ := layout p args window inner arrived
  have tail_ := run scan ready arrived geo window cur (Guide.entry site p st) (6+b) (fun o rs abi df inv live logged charge current => by
    obtain ⟨push,user,apart⟩ := slots p o args abi live
    obtain ⟨r,⟨k,cap,hops⟩,read⟩ := Guide.toReadOfStdioInv site o.values o.store st inv.1 push user
    have fr : KeptBytes o.store r.mem (Guide.readWrites site o.values) := read.mem ▸ Guide.readFrame site o.values o.store
    have last := costOfRoom inv.1.budget (fun _ => apart.outputRoom fr inv.1)
    obtain ⟨_,eq⟩ := fr.eq
    have here := next p o rs r args abi live logged read (read.df.trans (df.trans args.df)) (inv.afterWrites fr apart)
      (Nat.le_trans last (Nat.le_trans charge (Nat.add_le_add_right cost _))) (current.of_tasks (by rw [eq]) (by rw [eq]))
    exact ⟨_,Guide.resume args abi st,(CallsInvariant.steps (fun loc => loc "chat" _ site.back _ ForwardSite.lookup
      (by cases site <;> rfl)) hops here).mono (by omega)⟩) stop fault
  have orient : (if first then 107 else 71 : Nat)≤107 := by cases first <;> decide
  apply (CallsInvariant.steps (fun loc => ?_) path tail_).mono (by omega)
  exact loc "chat" _ site.label _ ForwardSite.lookup (by cases site <;> rfl)

end ProvableZdr.Llama2c.ChatLoop.Output.GuideCost
