import ProvableZdr.Llama2c.ChatLoop.Public.PromptCalls

namespace ProvableZdr.Llama2c.ChatLoop.Public
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Output Loop Musl.Stdio Mallocng

/-- Layout of the reached guide printf. Its caller chooses what the
    formatter preserves in memory to admit the immediately following fgets. -/
def GuidePrintAt {K : Knows} {α : Type} (a : Activation) (d : PromptCalls a.session)
    (obs : KernelState → Decision → List α) (Q : List α → Thread KernelData → Prop) (acc : List α)
    (site : Guide.Site) (v : Regs) (m : KernelData) (H : HeapState) (phase : InputPhase)
    (atRead : List α → Regs → KernelData → Call → Prop) : Prop :=
  Musl.Fmt.Region m (word v 4-232) 232 ∧ StackApart m a.files [(word v 4-8,8)] ∧
  ∃ keep : KernelData → Prop,
    (∀ p, Guide.PrintArgs site v m p → InputWindow a.session H a.files phase p.mem →
      GuideCost.Ready (K:=K) a.tid obs Q acc d.dryCost p a.session H a.files phase
        (.piece site.literal site.bytes) keep history d.printLimit) ∧
    (∀ p o, Guide.PrintArgs site v m p → p.Returns o → keep o.store → Musl.Fmt.Region o.store (word o.values 4-8) 8 ∧
      Musl.Fmt.Region o.store (word o.values 4+16) 8 ∧ StackApart o.store a.files (Guide.readWrites site o.values)) ∧
    ∀ p o rs r, Guide.PrintArgs site v m p → p.Returns o → keep o.store → history.holds rs →
      Guide.ReadArgs site o.values o.store r → r.args[22]=v[22] → InputWindow a.session H a.files phase r.mem →
      outputUsed a.session r.mem≤outputUsed a.session m+site.bytes.length → CallsTaskEntry r.mem a.tid →
      atRead (acc++callsObserved obs rs) o.values o.store r

theorem GuidePrintAt.run {K : Knows} {L : Lifting Img.image K} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {acc : List α}
    {a d site v m H phase atRead} (ready : GuidePrintAt (K:=K) a d obs Q acc site v m H phase atRead)
    (window : InputWindow a.session H a.files phase m) (task : CallsTaskEntry m a.tid) (st : Frames) (b : Nat)
    (next : ∀ w k rs r, atRead (acc++callsObserved obs rs) w k r → Guide.ReadArgs site w k r →
      Guide.ReadRegisters v w → word w 3=word v 3 → word w 12=word v 12 → w[22]=v[22] →
      history.holds rs → InputWindow a.session H a.files phase r.mem →
      outputUsed a.session r.mem≤outputUsed a.session m+site.bytes.length → CallsTaskEntry r.mem a.tid →
      CallsSegment L a.tid obs Q b (acc++callsObserved obs rs) (Guide.reading site r st)) :
    CallsSegment L a.tid obs Q (d.guideCost site+b) acc (Guide.start site v m st) := by
  obtain ⟨room,sep,keep,layout,slots,arrive⟩ := ready
  apply GuideCost.prompt d.dryRun site st window room sep task keep history layout slots b
  intro p o rs r args abi kept trace read flags win price current
  obtain ⟨bx,bp,r12,sam,_,_,ctrl⟩ := args.saved.trans abi.2.2
  have stack : word o.values 4=word v 4 := by rw [abi.2.1,args.rsp,BitVec.sub_add_cancel]
  exact next _ _ rs r (arrive p o rs r args abi kept trace read flags win price current) read
    ⟨stack,bp,sam,ctrl⟩ bx r12 (read.df.symm.trans flags) trace win price current

end ProvableZdr.Llama2c.ChatLoop.Public
