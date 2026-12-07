import ProvableZdr.Llama2c.ChatLoop.Prompt.RouteEncode
import ProvableZdr.Llama2c.ChatLoop.Prompt.ReadGame

namespace ProvableZdr.Llama2c.ChatLoop.Guide
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Fmt
open Musl.Stdio (Session OpenFileSlot InputPhase)

/-- After the public input game, the saved user pointer identifies the exact
    C string produced by the preceding strip. No second assumption about the
    user-buffer bytes is needed at the formatter. -/
theorem trimmedSources {again : Bool} {o p user w session H files phase sys}
    (trimmed : Trimmed (userSite again) o p user w session H files phase)
    (e : Prompt.Entry (template again sys) w (LineCall.finished (userSite again) o.values o.store p user))
    (sysCap : sys.length≤510) (userCap : user.length≤510)
    (system : again=false → CString (LineCall.finished (userSite again) o.values o.store p user) (word w 4+144) sys)
    (table : ∀ t∈Prompt.tables, Musl.Fmt.Print.TableAt (LineCall.finished (userSite again) o.values o.store p user) t [] ∧
      Apart (LineCall.finished (userSite again) o.values o.store p user) t.addr t.size (Prompt.base (word w 4)) 3648)
    (df : w[22].get 1=0) :
    Prompt.Sources (template again sys) w (LineCall.finished (userSite again) o.values o.store p user) sys user := by
  have addr := (trimmed.userPtr (by cases again <;> decide)).symm.trans e.user
  exact ⟨by omega,by omega,fun h => system (by cases again <;> simp [template] at h ⊢),addr ▸ trimmed.string,table,df⟩

/-- The counted segment can enter the real encode call with any outer frames.
    The continuation receives the original user-loop context, the actual six
    ABI arguments, memory frame and current task after sprintf's stores. -/
theorem encodeSegment {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {acc : List α}
    {B : PrintCall → Nat} (fmt : Print.SprintfObligation B) (again : Bool) (v : Regs) (m : KernelData)
    (st : List (Frame KernelData)) {sys user : List UInt8} (task : CallsTaskEntry m tid)
    (system : again=false → CString m (word v 4+144) sys)
    (e : Prompt.Entry (template again sys) v m) (src : Prompt.Sources (template again sys) v m sys user)
    (limit b : Nat) (cost : ∀ fa, let c := Prompt.activation (template again sys) v fa m sys user
      Print.SprintfEntry c → B c≤limit)
    (next : ∀ a n, let s := template again sys
      let bytes := s.format.render (Prompt.firstArg s sys user) user
      let t := Prompt.Encode.called (Prompt.Encode.repeated s) a n
      Prompt.Encode.Handoff s v m a n bytes → KeptBytes m n (Prompt.Encode.renderWrites s (word v 4) (bytes.length+1)++[(word v 4-8,8)]) →
      CallsTaskEntry n tid → CallsSegment L tid obs Q b acc (t.withStack (t.stack++st))) :
    CallsSegment L tid obs Q (limit+31+b) acc (Strip.block (userSite again) .next v m st) := by
  obtain ⟨fa,a,n,pre,⟨j,hj,hops⟩,pass,frame⟩ := userToEncode fmt again v m st system e src
  obtain ⟨back,mem⟩ := frame.eq
  have current : CallsTaskEntry n tid := task.of_tasks (by rw [mem]) (by rw [mem])
  have loc : ExpiryLocalImage Img.image → ExpiryLocal Img.code (Strip.block (userSite again) .next v m st).cursor.body :=
    fun site => site "chat" _ (Strip.label (userSite again) .next) _ ForwardSite.lookup (by cases again <;> rfl)
  have price := cost fa pre
  exact (CallsInvariant.steps loc hops (next a n pass frame current)).mono (by omega)

end ProvableZdr.Llama2c.ChatLoop.Guide
