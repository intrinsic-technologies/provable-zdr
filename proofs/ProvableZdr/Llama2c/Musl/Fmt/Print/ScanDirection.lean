import ProvableZdr.Llama2c.Musl.Fmt.Print.StringScan
import ProvableZdr.Llama2c.Musl.Fmt.Scan.Keep
import ProvableZdr.Llama2c.Musl.Fmt.Scan.Step

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

set_option maxRecDepth 8192 in
theorem lookupStrnlen : image.func "strnlen" = some (Fn.strnlen.ir place_strnlen) :=
  Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.strnlen.fn,place_strnlen⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="strnlen")) rfl

private abbrev frame : Frame KernelData := .call "strnlen" 1 (some ⟨64,Strnlen.returnPC⟩)
private noncomputable abbrev wrapper (b : Nat) (body : Placement → Body KernelData) (v : Regs) (m : KernelData) :
    Thread KernelData := ⟨"strnlen",b,0,⟨v,body place_strnlen,m⟩,[]⟩

/-- The only nested frame in this wrapper returns to its second block. -/
private inductive ScanPhase (d : Value) : Thread KernelData → Prop where
  | search (b : Nat) (v : Regs) (m : KernelData) (body : Body KernelData)
      (hb : (Fn.memchr.ir place_memchr).blocks b=some body) (df : v[22]=d) :
      ScanPhase d ⟨"memchr",b,0,⟨v,body,m⟩,[frame]⟩
  | finish (v : Regs) (m : KernelData) (df : v[22]=d) : ScanPhase d (wrapper 1 Fn.strnlen.b1 v m)

private def ScanGood (d : Value) : Thread.Outcome KernelData → Prop
  | .next u => ScanPhase d u
  | .done o => o.values[22]=d
  | _ => True

private theorem scanEnter {d v m} (b : Nat) (df : v[22]=d) :
    ScanGood d (.ofOption (Thread.enter image "memchr" b v m [frame])) := by
  rw [Thread.enter_of_func lookupMemchr]
  cases hb : (Fn.memchr.ir place_memchr).blocks b with
  | none => trivial
  | some body => exact ScanPhase.search b v m body hb df

private theorem phaseStep {d t} (h : ScanPhase d t) : ScanGood d (t.blockStep image) := by
  cases h with
  | search b v m body hb df =>
    rw [Thread.blockStep_enter lookupMemchr]
    obtain ⟨passes,local_⟩ := memchr_blocks b body hb
    have prop := Body.passes_eval image.code body passes v m
    have loc := Body.localOnly_eval image.code body local_ v m
    generalize eq : body.eval (dialect image.code) v m = tr at prop loc ⊢
    cases tr with
    | stuck => trivial
    | call => exact loc.elim
    | jump dest =>
      obtain ⟨l,v',m'⟩ := dest
      obtain ⟨b',rfl⟩ := loc
      rw [Thread.transfer_jump_local]
      exact scanEnter b' ((prop 22 (by decide : 22<Reg.count) (by decide : 22<Reg.count) (by decide : 22<Reg.count) (by decide)).trans df)
    | returned o =>
      rw [Thread.transfer_returned]
      unfold frame
      rw [Thread.ret_call]
      split
      · rw [Thread.enter_of_func lookupStrnlen]
        exact ScanPhase.finish o.values o.store ((prop 22 (by decide) (by decide) (by decide)).trans df)
      · trivial
  | finish v m df =>
    rw [Thread.blockStep_enter lookupStrnlen,Fn.strnlen.b1_eval]
    repeat' first | (split <;> try trivial) | (rw [Thread.transfer_returned,Thread.ret_nil]; exact df)

/-- Every completed call of the real strnlen/memchr pair preserves DF. -/
theorem strnlenDirection {c : Call} {t o n}
    (room : StackWords.Room 5 c) (entry : Thread.enterFn image "strnlen" c.args c.mem []=some t)
    (run : ExecWithin image n t o) : o.values[22]=c.args[22] := by
  have start : t=wrapper 0 Fn.strnlen.b0 c.args c.mem := by
    rw [Thread.enterFn_of_func lookupStrnlen,Thread.enter_of_func lookupStrnlen] at entry
    exact (Option.some.inj entry).symm
  subst t
  have wr (i : Strnlen.Slot) (h : i≠0) := room.write i h
  have edge : ScanGood c.args[22] ((wrapper 0 Fn.strnlen.b0 c.args c.mem).blockStep image) := by
    rw [Thread.blockStep_enter lookupStrnlen,Fn.strnlen.b0_eval]
    dsimp only
    simp only [image_code,writable_memStore_iff]
    erw [ite_eq_left (wr 1 (by decide)),ite_eq_left (wr 2 (by decide)),ite_eq_left (wr 4 (by decide))]
    rw [Thread.transfer_call_fn,Thread.enterFn_of_func lookupMemchr]
    rw [show place_strnlen.pc Fn.strnlen.code 8 = Strnlen.returnPC by decide +kernel]
    apply scanEnter
    rfl
  have allPhases {d u out} (exec : Thread.Exec image u out) (p : ScanPhase d u) : out.values[22]=d := by
    clear run edge entry wr room
    induction exec with
    | done h => exact (show ScanGood _ (.done _) from h ▸ phaseStep p)
    | next h _ ih => exact ih (show ScanGood _ (.next _) from h ▸ phaseStep p)
  cases run.exec with
  | done h => rw [h] at edge; exact edge
  | next h rest => rw [h] at edge; exact allPhases rest edge

def stringScanDFSpec : FnSpec KernelData :=
  {stringScanSpec with post := fun c o => stringScanSpec.post c o ∧ o.values[22]=c.args[22]}

theorem stringScanDFWithin : SatisfiesWithin image "strnlen" stringScanDFSpec
    (fun c => 9*c.bytes.length+71) :=
  by
    apply SatisfiesWithin.post_and stringScanWithin
    intro c args m t o pre ent run _
    obtain ⟨⟨rfl,rfl⟩,_,room,_⟩ := pre
    exact strnlenDirection room ent run

end ProvableZdr.Llama2c.Musl.Fmt.Print
