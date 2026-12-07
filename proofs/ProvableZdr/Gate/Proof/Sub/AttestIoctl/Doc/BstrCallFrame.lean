import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.BstrPostCases
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.BstrMaxCall
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MapMaxWalk
import ProvableZdr.Gate.Proof.Skeleton.Pid1Frames

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Bstr
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Receive
open MapMaxDraft (ArgsF FrameK HeadR HeadLegP)
open X86 X86Proofs
open AttestEnc (AttestWord)

/-- The concrete arguments are needed only for the result at the outer return.
The control path and its PID-1 selection hold for every activation. -/
def Inputs (a : KernelState) (E : Env) : Prop :=
  E.a = a ∧ E.Ok ∧ ArgsF E.a E.o 16 E.d E.b E.raw E.pos

def First (a x : KernelState) : Prop :=
  Control.selected x ∧ ∃ p : B1, x.RIP = p.pc ∧ ∀ E, Inputs a E → p.holds E x

def Second (a x : KernelState) : Prop :=
  Control.selected x ∧ ((∃ p : B2, x.RIP = p.pc ∧ ∀ E, Inputs a E → p.holds E x) ∨
    x.RIP = 0x40639c)

def InnerCall (e : Edge) : Prop :=
  stackChange e = .push ⟨e, 5⟩ ∧ e.before.RIP.toNat = 0x406320

theorem inputs_at_call {a : KernelState} (sp : a.regValue .rsp = 0x4479d0)
    {o d b raw pos} (args : ArgsF a o 16 d b raw pos) : Inputs a ⟨a,o,d,b,raw,pos⟩ := by
  obtain ⟨_,_,_,le,sep⟩ := And.intro args.1 args.2
  unfold MapMaxDraft.Sep at sep
  rw [sp] at sep
  obtain ⟨oLo,dLo,bLo,oHi,dHi,bHi,od,bo,bd⟩ := sep
  exact ⟨rfl, ⟨sp,oLo,oHi,dLo,dHi,bLo,bHi,od,bo,bd,le⟩, args⟩

theorem at_outer_call {h w x y i es} (inv : Invariant installed h x w) (sel : Control.selected x)
    (site : x.RIP.toNat = 0x40304d) (sp : x.regValue .rsp = 0x4479d0)
    (step : Engine.step P x (.run i) = .next y es) : First x y := by
  obtain ⟨tables,rip,rsp,_,regs,frame⟩ := AttestEnc.gate_call_direct_mem (target := 0x406310)
    inv.endpoint.refined.machine sel (by rw [site]; decide +kernel) (by rw [site]; decide +kernel)
    step (by rw [sp]; decide)
  refine ⟨Receive.selected_of_tables sel tables,.p310,rip,?_⟩
  intro E arg
  obtain ⟨rfl,ok,di,si,_⟩ := arg
  refine ⟨rip, ⟨regs _ (by decide),regs _ (by decide),regs _ (by decide),regs _ (by decide)⟩,
    by rw [rsp,sp]; rfl, (regs _ (by decide)).trans (BitVec.toNat_inj.mp (by rw [di]; exact (ofNat_toNat' (by have := ok.oHi; omega)).symm)),
    (regs _ (by decide)).trans (BitVec.toNat_inj.mp (by rw [si]; exact (ofNat_toNat' (by have := ok.dHi; omega)).symm)), regs _ (by decide), regs _ (by decide), ?_⟩
  intro z hz
  apply frame
  rw [sp]
  exact hz

theorem head_args {a E x h w} (inv : Invariant installed h x w) (sel : Control.selected x)
    (input : Inputs a E) (src : B1.p320.holds E x) :
    ArgsF x 0x4479a0 0x18 E.d E.b E.raw E.pos := by
  obtain ⟨_,ok,_,_,dec,pos,_⟩ := input
  obtain ⟨_,_,sp,di,si,_,_,mem,_⟩ := src
  have dLo := ok.dLo
  have bLo := ok.bLo
  have spN : (x.regValue .rsp).toNat = 0x4479a0 := by rw [sp]; rfl
  refine ⟨by rw [di]; rfl, by rw [si]; exact ofNat_toNat' (by have := ok.dHi; omega),
    MapMaxDraft.decAt_of_same inv.endpoint.refined.machine sel
      (fun z hz => mem z (.inr (by rcases hz with hz | hz <;> omega))) dec, pos, ?_⟩
  unfold MapMaxDraft.Sep
  rw [spN]
  exact ⟨by decide,by omega,by omega,by decide,ok.dHi,ok.bHi,.inl (by omega),.inr (by omega),ok.bd⟩

theorem after_head {E : Env} {x y} (ok : E.Ok) (src : B1.p320.holds E x)
    (args : ArgsF x 0x4479a0 0x18 E.d E.b E.raw E.pos) (result : HeadR x y)
    (rip : y.RIP = x.RIP + 5) : B2.p325.holds E y := by
  obtain ⟨pc,kp,sp,_,_,r14,bx,mem,«slots»⟩ := src
  obtain ⟨regs,frame,head⟩ := result _ _ _ _ _ args
  have dLo := ok.dLo
  have spN : (x.regValue .rsp).toNat = 0x4479a0 := by rw [sp]; rfl
  unfold MapMaxDraft.FrameK at frame
  rw [spN] at frame
  have keep : Kp E.a y := ⟨(regs .rbp (by simp)).trans kp.1,(regs .r12 (by simp)).trans kp.2.1,
    (regs .r13 (by simp)).trans kp.2.2.1,(regs .r15 (by simp)).trans kp.2.2.2⟩
  have saved : Slots E.a y := by
    constructor
    · intro j hj
      exact (frame _ (by omega) (by omega) (by omega)).trans («slots».1 j hj)
    · intro j hj
      exact (frame _ (by omega) (by omega) (by omega)).trans («slots».2 j hj)
  have fr : FrameB E y := by
    intro z out dec stk
    exact (frame z (by omega) dec (by omega)).trans (mem z (by omega))
  refine ⟨by rw [rip,pc]; rfl, keep,
    ⟨(regs .rsp (by simp)).trans sp,(regs .rbx (by simp)).trans bx,
     (regs .r14 (by simp)).trans r14,saved,fr⟩, ?_⟩
  rcases head with ⟨tag,major,v,p,majorAt,val,dc,parse⟩ | bad
  · refine .inl ⟨tag,major,majorAt,fun two => ?_⟩
    have hd := parse (.inl two)
    rw [two] at hd
    obtain ⟨_,fit,small⟩ := cborHead_bounds hd
    obtain ⟨w0,w8,w16,bad,raw⟩ := dc
    have bound := ok.bHi
    exact ⟨v,p,attest_of_word small val, ⟨attest_of_word (by omega) w0,attest_of_word (by omega) w8,
      attest_of_word (by omega) w16,bad,fun j hj => Receive.gateByte_of_bytesAt raw j hj⟩,hd⟩
  · exact .inr bad

theorem cross (head : HeadLegP) (a : KernelState) : CallCross (First a) (Second a) InnerCall := by
  intro Q mid eC eR w w' call first prior post _ interval popped step
  obtain ⟨push,atC⟩ := call
  obtain ⟨sel,p,pc,all⟩ := first
  have at320 : p = .p320 := by cases p <;> first | rfl | (rw [pc] at atC; exact absurd atC (by decide))
  subst p
  obtain ⟨v,arch⟩ := Sub.Kept.inv_split prior (pre := Q) (x := eC) (tail := mid) rfl
  obtain ⟨res,selected,rip,sel'⟩ := MapMaxDraft.cross_leg ZdrInstance.pid1RetAlignedOwn
    ZdrInstance.pid1LiveFramesOwn head (callPC := 0x406320) (callee := 0x405e70)
    (by decide) (by decide +kernel) MapMaxDraft.head_rets MapMaxDraft.head_text
    (by decide +kernel) prior push interval popped step atC
  refine ⟨⟨sel',.inl ⟨.p325,by rw [rip,pc]; rfl,fun E args => ?_⟩⟩,fun y hy => selected y (.tail _ hy)⟩
  exact after_head args.2.1 (all E args) (head_args arch sel args (all E args)) res rip

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Bstr
