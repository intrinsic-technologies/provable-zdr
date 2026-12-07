import ProvableZdr.Llama2c.ChatLoop.Prompt.StaticLoad
import ProvableZdr.Llama2c.ChatLoop.Prompt.InputEncode

namespace ProvableZdr.Llama2c.ChatLoop.Guide
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift LinuxUser LinuxUserProofs Musl.Stdio

/-- Live formatter inputs before the user fgets instruction. The first user
    path carries the system buffer; only repeated prompts reuse the two pointers. -/
structure BeforeUser (again : Bool) (v : Regs) (m : KernelData) (sys : List UInt8) : Prop where
  room : Prompt.Room m (word v 4)
  inputs : InputApart m (word v 4)
  aligned : (word v 4).toNat.mod 16=0
  literals : Prompt.Literals m
  vector : ∀ i, OutsideInput m (word v 4) (Prompt.literal i) 16
  table : ∀ t∈Prompt.tables, Musl.Fmt.Print.TableAt m t [] ∧ OutsideInput m (word v 4) t.addr t.size
  previous : again=true → memLoad m (word v 4+16) 64=word v 4+656
  repeatDst : again=true → memLoad m (word v 4+48) 64=word v 4+1168
  repeatFmt : again=true → memLoad m (word v 4+56) 64=word v 4+96
  system : again=false → CString m (word v 4+144) sys
  systemPtr : again=false → word v 3=word v 4+144
  sysFit : sys.length≤510
  df : v[22].get 1=0

theorem BeforeUser.destination {again v m sys r} (g : BeforeUser again v m sys)
    (args : ReadArgs (userSite again) v m r) : Fgets.dest r=word v 4+656 := by
  apply args.buffer.trans
  cases again with
  | false => rfl
  | true => exact g.previous rfl

/-- Establish the complete sprintf entry geometry, both input strings, and
    the four linked table words in the actual store after the FILE game and strip. -/
theorem afterUser {again v m a sys user session H files phase o rs w}
    (g : BeforeUser again v m sys) (args : ReadArgs (userSite again) v m a.caller)
    (fileRoom : Fgets.LineRoom a.caller a.caller.mem) (cap : user.length≤510)
    (ready : (Fgets.promptSpec user).pre a a.caller.args a.caller.mem)
    (post : (Fgets.promptSpec user).post a o rs)
    (trim : Trimmed (userSite again) o (Fgets.dest a.caller) user w session H files phase)
    (df : w[22]=v[22]) :
    let n := userResult again o (Fgets.dest a.caller) user
    (again=false → CString n (word w 4+144) sys) ∧
      Prompt.Entry (template again sys) w n ∧ Prompt.Sources (template again sys) w n sys user := by
  dsimp only
  have dst := g.destination args
  obtain ⟨outSp,endSp,view⟩ := userStack args ready post trim
  have keep {p bits} (outside : OutsideInput m (word v 4) p (bits/8)) (low : p.toNat+bits/8≤Memory.userLimit) :=
    userStatic args g.room outside dst low cap fileRoom ready post trim
  have literal : Prompt.Literals (userResult again o (Fgets.dest a.caller) user) :=
    ⟨fun i => ⟨(g.literals.read i).1,Accessible.of_space' view (g.literals.read i).2⟩,
      fun i => (keep (bits:=128) (g.vector i) (g.literals.read i).1).trans (g.literals.value i)⟩
  have tables : ∀ t∈Prompt.tables, Musl.Fmt.Print.TableAt (userResult again o (Fgets.dest a.caller) user) t [] ∧
      Apart (userResult again o (Fgets.dest a.caller) user) t.addr t.size (Prompt.base (word w 4)) 3648 := by
    intro t present
    obtain ⟨table,sep⟩ := g.table t present
    have width : 8*t.size/8=t.size := by omega
    refine ⟨⟨⟨table.readable.1,Accessible.of_space' view table.readable.2⟩,?_,by simp⟩,?_⟩
    · exact (keep (bits:=8*t.size) (by rw [width]; exact sep) (by rw [width]; exact table.readable.1)).trans table.load
    · rw [endSp]; exact Apart.of_space' view sep.stack
  have system (first : again=false) : CString (userResult again o (Fgets.dest a.caller) user) (word w 4+144) sys := by
    subst again
    exact systemAfterUser args g.room g.inputs (g.system rfl) g.sysFit cap fileRoom ready post trim
  have repeated (h : template again sys=.repeatUser) : again=true := by
    cases again with
    | true => rfl
    | false => simp [template,formatSite] at h; split at h <;> contradiction
  have saved (off : Nat) (ok : off+8≤656) (outside : 24≤off) :=
    userLocal args g.room g.inputs dst cap fileRoom ready post trim off ok (fun _ => Or.inr outside)
  have abi := (Fgets.prompt_bytes post).1
  have entry : Prompt.Entry (template again sys) w (userResult again o (Fgets.dest a.caller) user) := by
    refine ⟨endSp ▸ g.room.ofSpace view,endSp ▸ g.aligned,literal,?_,?_,?_,?_,?_⟩
    · rw [endSp]; exact Apart.of_space' view (g.vector 1).stack
    · exact (trim.userPtr (by cases again <;> decide)).trans (dst.trans (congrArg (·+656) endSp.symm))
    · intro h; exact (saved 48 (by decide) (by decide)).trans ((g.repeatDst (repeated h)).trans (congrArg (·+1168) endSp.symm))
    · intro h; exact (saved 56 (by decide) (by decide)).trans ((g.repeatFmt (repeated h)).trans (congrArg (·+96) endSp.symm))
    · intro h
      cases again with
      | true => contradiction
      | false =>
        have before : word a.caller.args 3=word v 3 := args.bx
        exact trim.regs.bx.trans (abi.2.2.1.trans (before.trans ((g.systemPtr rfl).trans (congrArg (·+144) endSp.symm))))
  exact ⟨system,entry,trimmedSources trim entry g.sysFit cap system tables (df ▸ g.df)⟩

end ProvableZdr.Llama2c.ChatLoop.Guide
