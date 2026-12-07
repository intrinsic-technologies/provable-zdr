import ProvableZdr.Llama2c.ChatLoop.Public.GuidePrint

namespace ProvableZdr.Llama2c.ChatLoop.Public
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Output Loop Musl.Stdio Mallocng

/-- Physical formatter layout and the two saved arguments before user fgets.
    The chat instruction proofs transport them through the read and sprintf. -/
structure UserMemory (a : Activation) (tokens : BitVec 64) (v : Regs) (m : KernelData) : Prop where
  room : Prompt.Room m (word v 4)
  inputs : Guide.InputApart m (word v 4)
  aligned : (word v 4).toNat.mod 16=0
  literals : Prompt.Literals m
  vector : ∀ i, Guide.OutsideInput m (word v 4) (Prompt.literal i) 16
  table : ∀ t∈Prompt.tables, Musl.Fmt.Print.TableAt m t [] ∧ Guide.OutsideInput m (word v 4) t.addr t.size
  whole : StackApart m a.files [(Prompt.base (word v 4),3648)]
  array : memLoad m (word v 4+8) 64=tokens
  tokenizer : memLoad m (word v 4+32) 64=word a.caller.args 6

/-- Precondition at the encode CALL produced by the formatter in this store.
    Admission sees the exact caller frame, prompt, input window and charge. -/
def RenderedAt {K : Knows} {α : Type} (a : Activation) (tokens : BitVec 64) (d : PromptCalls a.session)
    (obs : KernelState → Decision → List α) (Q : List α → Thread KernelData → Prop) (acc : List α)
    (site : Prompt.Site) (w : Regs) (m : KernelData) (bytes : List UInt8)
    (H : HeapState) (phase : InputPhase) (cap : Nat) : Prop :=
  ∀ regs n, Prompt.Encode.Handoff site w m regs n bytes →
    KeptBytes m n (Prompt.Encode.renderWrites site (word w 4) (bytes.length+1)++[(word w 4-8,8)]) →
    word regs 7=word a.caller.args 6 → word regs 8=tokens → regs[22].get 1=0 →
    InputWindow a.session H a.files phase n → outputUsed a.session n≤cap → CallsTaskEntry n a.tid →
    EncodeAt (K:=K) a tokens d obs Q acc (Prompt.Encode.repeated site) ⟨regs,n⟩

abbrev FirstSite (a : Activation) := Guide.template false a.session.systemLine
abbrev FirstBytes (a : Activation) := (FirstSite a).format.render (Prompt.firstArg (FirstSite a) a.session.systemLine a.session.userLine) a.session.userLine

theorem firstSite_first (a : Activation) : Prompt.Encode.repeated (FirstSite a)=false := by
  change Prompt.Encode.repeated (if a.session.systemLine=[] then .first else .system)=false
  split <;> rfl

/-- The public user fgets admission, its reply rule, and the encoder
    admission in the resulting store. The old system string is protected
    by the preceding user-guide printf. -/
def FirstReadAt {K : Knows} {α : Type} (a : Activation) (tokens : BitVec 64) (d : PromptCalls a.session)
    (obs : KernelState → Decision → List α) (Q : List α → Thread KernelData → Prop)
    (H : HeapState) (cap : Nat) (acc : List α) (v : Regs) (m : KernelData) (r : Call) : Prop :=
  UserMemory a tokens v m ∧ CString m (word v 4+144) a.session.systemLine ∧
  ∃ f : Fgets.Prompt, f.caller=r ∧ Guide.Gateway f a.session.userLine a.session H a.files (.user 0) .marker ∧
    ∀ o rs, (Fgets.promptSpec a.session.userLine).post f o rs →
      history.holds rs ∧ outputUsed a.session o.store≤outputUsed a.session r.mem ∧
      ∀ w, Guide.Trimmed .first o (Fgets.dest r) a.session.userLine w a.session H a.files .marker →
        RenderedAt (K:=K) a tokens d obs Q (acc++callsObserved obs rs) (FirstSite a) w
          (Guide.userResult false o (Fgets.dest r) a.session.userLine) (FirstBytes a) H .marker cap

/-- Count continuation shared by initial and repeated prompts. The bound
    is relative to the invoking guide and includes the assistant literal. -/
abbrev CountNext {K : Knows} (L : Lifting Img.image K) {α : Type} (a : Activation) (tokens : BitVec 64)
    (obs : KernelState → Decision → List α) (Q : List α → Thread KernelData → Prop)
    (base : List α) (again : Bool) (pos cap : Nat) (st : Frames) (b : Nat) :=
  ∀ acc w k H phase, CountEntry (a.loop tokens) again pos w k → MemoryAt (a.loop tokens) k H phase →
    a.persistent k → Logged obs base acc → outputUsed a.session k≤cap →
    CallsSegment L a.tid obs Q b acc (Assistant.count again w k st)

theorem FirstReadAt.count {K : Knows} {L : Lifting Img.image K} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {base acc : List α}
    {a tokens d H cap v m r} (admits : FirstReadAt (K:=K) a tokens d obs Q H cap acc v m r)
    (args : Guide.ReadArgs .first v m r) (regs : CallerRegs a v) (system : word v 3=word v 4+144)
    (df : v[22].get 1=0) (fit : a.session.systemLine.length≤510) (task : CallsTaskEntry r.mem a.tid)
    (log : Logged obs base acc) (charge : outputUsed a.session r.mem≤cap)
    (st : Frames) (b : Nat) (next : CountNext L a tokens obs Q base false 0 (cap+11) st b) :
    CallsSegment L a.tid obs Q (d.userCost+b) acc (Guide.reading .first r st) := by
  obtain ⟨geo,sys,f,rfl,gateway,after_⟩ := admits
  have before : Guide.BeforeUser false v m a.session.systemLine :=
    ⟨geo.room,geo.inputs,geo.aligned,geo.literals,geo.vector,geo.table,
     (fun h => nomatch h),(fun h => nomatch h),(fun h => nomatch h),fun _ => sys,fun _ => system,fit,df⟩
  have game := Guide.readToEncodeWithCharge (L:=L) (obs:=obs) (Q:=Q) (acc:=acc) before args gateway geo.whole
    (d.lineRead _ (.inr rfl)) d.sprintfRun d.sprintfLimit (d.toCount+b) (d.sprintfPrice false) st task
    (fun o rs w values n post trim handoff frame tok array flags cost win cur => by
      obtain ⟨tr,fee,reached⟩ := after_ o rs post
      have budget := Nat.le_trans cost (Nat.le_trans fee charge)
      have ptr := array.trans geo.array
      have admission := reached w trim values n handoff frame (tok.trans geo.tokenizer) ptr (flags ▸ df) win budget cur
      have held := regs.afterRead (Guide.ReadRegisters.ofLine args (Fgets.prompt_bytes post).1 trim)
      apply admission.count handoff held (pos:=0) (by rw [firstSite_first]; rfl) ptr cur st b
      intro w' k heap ph io count mem live printed tail
      rw [firstSite_first] at count ⊢
      exact next _ w' k heap ph count mem live ((log.append tr).append printed) (Nat.le_trans tail (Nat.add_le_add_right budget 11)))
  exact game.mono (by unfold PromptCalls.userCost; omega)

end ProvableZdr.Llama2c.ChatLoop.Public
