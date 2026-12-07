import ProvableZdr.Llama2c.ChatLoop.Prompt.Route

namespace ProvableZdr.Llama2c.ChatLoop.Guide
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Fmt

def userSite (again : Bool) : Site := if again then .again else .first
def template (again : Bool) (sys : List UInt8) : Prompt.Site := if again then .repeatUser else formatSite sys

private theorem selected (again : Bool) (v : Regs) (m : KernelData) (st : List (Frame KernelData))
    {sys : List UInt8} (system : again=false → CString m (word v 4+144) sys) :
    ∃ w, StepsLe Img.image 2 (Strip.block (userSite again) .next v m st)
      ((Prompt.entry (template again sys) w m).withStack st) ∧ Keep v w ∧ w[22]=v[22] := by
  cases again with
  | false => exact nextFormat v m st (system rfl)
  | true => exact ⟨v,(StepsLe.refl ..).mono (by decide),Keep.refl _,rfl⟩

theorem formatInputs {s v w m sys user} (e : Prompt.Entry s v m) (src : Prompt.Sources s v m sys user)
    (keep : Keep v w) (df : w[22]=v[22]) : Prompt.Entry s w m ∧ Prompt.Sources s w m sys user := by
  have rsp : word w 4=word v 4 := congrArg (Value.get 64) keep.2.1
  have bx : word w 3=word v 3 := congrArg (Value.get 64) keep.1
  exact ⟨⟨rsp ▸ e.room,rsp ▸ e.aligned,e.literals,rsp ▸ e.separate,rsp ▸ e.user,
    fun h => rsp ▸ e.repeatDst h,fun h => rsp ▸ e.repeatFmt h,fun h => by rw [rsp,bx]; exact e.system h⟩,
    ⟨src.sysLen,src.userLen,fun h => rsp ▸ src.sysText h,rsp ▸ src.userText,fun a h => rsp ▸ src.table a h,df ▸ src.df⟩⟩

private theorem original {s v w m a n bytes} (keep : Keep v w) (df : w[22]=v[22]) (h : Prompt.Encode.Handoff s w m a n bytes) :
    Prompt.Encode.Handoff s v m a n bytes := by
  have sp : word w 4=word v 4 := congrArg (Value.get 64) keep.2.1
  have r14 : word w 14=word v 14 := congrArg (Value.get 64) keep.2.2.2.2.2.1
  exact ⟨sp ▸ h.tokenizer,sp ▸ h.text,h.rendered,h.bos,h.eos,sp ▸ h.tokens,sp ▸ h.count,sp ▸ h.rsp,
    h.returnWord,h.returnRead,h.countWritable,h.bx,h.bp.trans (congrArg (Value.get 64) keep.2.2.1),
    h.r12.trans (congrArg (Value.get 64) keep.2.2.2.1),h.r13.trans (congrArg (Value.get 64) keep.2.2.2.2.1),
    by simpa only [sp,r14] using h.r14,h.r15.trans (congrArg (Value.get 64) keep.2.2.2.2.2.2.1),
    h.controls.trans keep.2.2.2.2.2.2.2,h.df.trans df,sp ▸ h.savedDst,sp ▸ h.savedFmt⟩

/-- Enter encode on the original caller stack after a completed user read.
    The first user line selects its template from the retained system string;
    the repeated-user path enters its own formatter directly. -/
theorem userToEncode {B : PrintCall → Nat} (fmt : Print.SprintfObligation B)
    (again : Bool) (v : Regs) (m : KernelData) (st : List (Frame KernelData)) {sys user : List UInt8}
    (system : again=false → CString m (word v 4+144) sys)
    (e : Prompt.Entry (template again sys) v m) (src : Prompt.Sources (template again sys) v m sys user) :
    ∃ fa a n, let s := template again sys
      let c := Prompt.activation s v fa m sys user
      let bytes := s.format.render (Prompt.firstArg s sys user) user
      let called := Prompt.Encode.called (Prompt.Encode.repeated s) a n
      Print.SprintfEntry c ∧ StepsLe Img.image (B c+31) (Strip.block (userSite again) .next v m st)
        (called.withStack (called.stack++st)) ∧
      Prompt.Encode.Handoff s v m a n bytes ∧
      KeptBytes m n (Prompt.Encode.renderWrites s (word v 4) (bytes.length+1)++[(word v 4-8,8)]) := by
  obtain ⟨w,front,keep,df⟩ := selected again v m st system
  obtain ⟨entry,source⟩ := formatInputs e src keep df
  obtain ⟨fa,a,n,pre,budget,pass,mem⟩ := Prompt.Encode.fromPromptWithEntry fmt entry source
  obtain ⟨j,bound,hops⟩ := budget
  have sp : word w 4=word v 4 := congrArg (Value.get 64) keep.2.1
  have act : Prompt.activation (template again sys) w fa m sys user=Prompt.activation (template again sys) v fa m sys user := by
    unfold Prompt.activation; rw [sp]
  rw [act] at bound pre
  have full := front.trans (show StepsLe Img.image j _ _ from ⟨j,Nat.le_refl _,hops.append st⟩)
  have priced : 2+j≤B (Prompt.activation (template again sys) v fa m sys user)+31 := by omega
  exact ⟨fa,a,n,pre,full.mono priced,original keep df pass,by simpa only [sp] using mem⟩

end ProvableZdr.Llama2c.ChatLoop.Guide
