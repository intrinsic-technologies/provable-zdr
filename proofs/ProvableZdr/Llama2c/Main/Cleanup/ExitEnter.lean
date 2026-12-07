import ProvableZdr.Llama2c.Main.Cleanup.ExitHandoff
import ProvableZdr.Llama2c.Main.Cleanup.Sites
import ProvableZdr.Llama2c.Main.BuildTransformer.ReturnBlock
import ProvableZdr.Llama2c.Main.Startup.InstructionFetch
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.InstructionSpan

namespace ProvableZdr.Llama2c.Main.Cleanup.CRT

open X86 X86Proofs X86Proofs.VM X86Proofs.Lift LinuxUser LinuxUser.Machine
open LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Platform
open Spec Spec.Llama2c Composition Composition.Concrete Composition.CallLegs

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

private noncomputable def pcAt (j : Nat) := Img.place_libc_start_main_stage2.pc
  Img.Fn.libc_start_main_stage2.code (Img.Fn.libc_start_main_stage2.code.firsts.get 2+j)

private theorem clean : ∀ j : Fin 2, Startup.Instruction.ordinary (pcAt j)=true := by
  delta Startup.Instruction.ordinary X86.Decode.selectForm X86.Syntax.Form.ofNames
  simp only [←Array.findSome?_toList]
  decide +kernel

private theorem bounds : ∀ j : Fin 2, 0x405ef3 ≤ (pcAt j).toNat ∧ (pcAt j).toNat < 0x405efa := by decide +kernel

private structure Inside (l : Launch) (ds p : List Decision) (x : State Img.image)
    (j : Nat) (t : Thread KernelData) : Prop where
  prefix_ : OutsidePrefix l ds p
  state : atPrefix l (ds++p)=x.machine
  history : ReturnStores (atPrefix l ds).external x.machine.external
  agree : Agrees Img.instrs.lifting x
  run : Running x l.tid t
  short : j<2
  path : StepsN Img.image j (before (argsOf (ThreadContext.capture (atPrefix l ds))) x.machine.external []) t

private inductive Position (l : Launch) (ds p : List Decision) (x : State Img.image) : Prop where
  | inside {j t} : Inside l ds p x j t → Position l ds p x
  | exit_ : atPrefix l (ds++p)=x.machine → SiteBoundary l .exit (ds++p) → Position l ds p x

variable {l : Launch} {ds p : List Decision} {x y : State Img.image} {j : Nat} {t : Thread KernelData}

private theorem Inside.pc (c : Inside l ds p x j t) : x.machine.RIP=pcAt j := by
  obtain ⟨name,label,index,_⟩ := BuildTokenizerSampler.localInsideBlock c.path callerFn (by change 0+j<2; have := c.short; omega) epilogueLocality.2
  obtain ⟨e,entry,rip⟩ := (runningAt c.agree c.run).2.rip
  change t.fn="libc_start_main_stage2" at name
  rw [name] at entry
  obtain rfl := Option.some.inj ((show Img.image.entry "libc_start_main_stage2" = some ⟨Img.Fn.libc_start_main_stage2.fn,Img.place_libc_start_main_stage2⟩ from rfl).symm.trans entry)
  change t.label=2 at label
  change t.index=0+j at index
  rw [label,index,Nat.zero_add] at rip
  exact rip

private theorem Inside.range (c : Inside l ds p x j t) :
    0x405ef3 ≤ x.machine.RIP.toNat ∧ x.machine.RIP.toNat < 0x405efa := by
  rw [c.pc]; exact bounds ⟨j,c.short⟩

private theorem Inside.away (c : Inside l ds p x j t) : publicRequest x.machine x.machine.RIP=none := by
  have range := c.range
  have miss (pc : BitVec 64) (above : 0x405efa ≤ pc.toNat) : x.machine.RIP ≠ pc := by
    intro eq; rw [eq] at range; omega
  simp only [publicRequest,ite_eq_right (miss 0x40639d (by decide)),ite_eq_right (miss 0x406040 (by decide)),ite_eq_right (miss 0x406127 (by decide))]

private theorem Inside.observed (c : Inside l ds p x j t) (i) : Observed l x.machine (.run i) := by
  have range := c.range
  have fetch := (Startup.Instruction.fetch c.agree c.run).2 (by change 0x401000 ≤ x.machine.RIP.toNat; omega)
    (by change x.machine.RIP.toNat+15 ≤ 0x401000+69718; omega)
  change fetchBytes x.machine=Startup.Instruction.window x.machine.RIP at fetch
  rw [c.pc] at fetch
  have good := clean ⟨j,c.short⟩
  change Startup.Instruction.cleanForm (X86.Decode.selectForm features64 (Startup.Instruction.window (pcAt j)))=true at good
  rw [←fetch] at good
  cases form : X86.Decode.selectForm features64 (fetchBytes x.machine) with
  | error _ => rw [form] at good; contradiction
  | ok f =>
    rw [form] at good
    have ok : (!Forbidden f)=true := good
    refine ⟨by simp [Composition.callAt],?_⟩
    intro q seen
    obtain rfl := List.mem_singleton.mp seen
    exact ⟨f,form,by simp only [Llama2c.AllowedIn,Llama2c.allowedAt,ok,Bool.true_or]⟩

private theorem Position.pending (pos : Position l ds p x) (before_ : ¬Here carry l .exit x.machine) :
    ∃ j t, Inside l ds p x j t := by
  cases pos with
  | inside c => exact ⟨_,_,c⟩
  | exit_ state bd => exact (before_ (state ▸ bd.1)).elim

private theorem Position.facts {H} (pos : Position l ds p x) (cut : CutState l .mainBack ds H)
    (at_ : At l .mainBack (atPrefix l ds)) : Safe l.initial x.machine l.tid l.ports ∧ KernelFacts l x.machine := by
  cases pos with
  | inside c =>
    have now := c.history.resources (t:=x.machine) (ReturnStores.Resources.atCut cut at_ (by decide))
    exact ⟨now.safe,now.kernel⟩
  | exit_ state bd =>
    obtain ⟨here,_,target⟩ := bd
    exact state ▸ ⟨here.1.2.2,target.kernel⟩

private theorem Inside.nextPrefix (c : Inside l ds p x j t) {d}
    (go : (linuxUserVM Img.image Img.instrs.knows).step x d=.next y []) :
    OutsidePrefix l ds (p++[d]) ∧ atPrefix l (ds++(p++[d]))=y.machine :=
  c.prefix_.next (c.state.symm ▸ (step_next go).1) (c.state.symm ▸ c.away)

private theorem Inside.executed {H i} (c : Inside l ds p x j t) (cut : CutState l .mainBack ds H)
    (at_ : At l .mainBack (atPrefix l ds)) (go : (linuxUserVM Img.image Img.instrs.knows).step x (.run i)=.next y []) :
    Position l ds (p++[.run i]) y := by
  obtain ⟨call,status,sp,mem,ret,keep,df,all,_⟩ := replay cut at_ c.history
  have lt := c.short
  have rest := ReturnBlock.tail c.path (Nat.le_of_lt lt) all
  rw [show 2-j=(1-j)+1 by omega] at rest
  cases rest with
  | @succ _ _ next _ step _ =>
    obtain ⟨z,moved,run,ag⟩ := Img.instrs.run_step step c.agree c.run i
    rw [go] at moved
    cases moved
    obtain ⟨prefix_,state⟩ := c.nextPrefix go
    have path := c.path.trans (.succ step (.zero _))
    by_cases short : j+1<2
    · have eq := (runningAt ag run).1.symm.trans (interiorStore path short)
      exact .inside ⟨prefix_,state,eq ▸ c.history,ag,run,short,eq.symm ▸ path⟩
    · have n : j+1=2 := by omega
      rw [n] at path
      obtain rfl := ReturnBlock.unique path all
      exact .exit_ state (reachedExit cut at_ c.history prefix_ state ag run status sp mem ret keep df)

private def spanFacts {H} (cut : CutState l .mainBack ds H) (at_ : At l .mainBack (atPrefix l ds)) :
    InstructionFacts.SpanFacts l Img.instrs .exit ds where
  holds p x := Position l ds p x
  safe := fun pos => (pos.facts cut at_).1
  network := fun pos id event => engine_network_absent id event ((pos.facts cut at_).2.socketAbsent id)
  zombies := by
    intro p x pos
    obtain ⟨_,_,one,_,_⟩ := (pos.facts cut at_).2.staged
    exact one.zombies
  outside := by
    intro p x pos early
    obtain ⟨_,_,c⟩ := pos.pending early
    exact c.away
  sites := by
    intro p x pos early
    obtain ⟨_,_,c⟩ := pos.pending early
    apply siteInCaller
    rw [c.state]; exact .inr c.range
  observe := by
    intro p x i pos early
    obtain ⟨_,_,c⟩ := pos.pending early
    exact c.observed i
  keepRun := by
    intro p x y i pos early go
    obtain ⟨_,_,c⟩ := pos.pending early
    exact c.executed cut at_ go
  keepSchedule := by
    intro p x pos early go
    obtain ⟨j,t,c⟩ := pos.pending early
    obtain ⟨span,state⟩ := c.nextPrefix go
    exact .inside ⟨span,state,c.history,c.agree,c.run,c.short,c.path⟩
  keepTrigger := by
    intro p x y file answers pos early go
    obtain ⟨j,t,c⟩ := pos.pending early
    rcases c.agree.trigger_every file answers with reject|⟨_,st,dl,tm,found,target,armed,moved,_⟩
    · rw [reject] at go; cases go
    rw [moved] at go; cases go
    obtain ⟨span,state⟩ := c.nextPrefix moved
    have shift := BuildTokenizerSampler.expiredPath c.path (fun pre lt => localCursor pre (Nat.lt_trans lt c.short)) file st dl tm
    rw [(runningAt c.agree c.run).1] at shift
    exact .inside ⟨span,state,c.history.expire found target armed tm,c.agree.expired ..,c.run.expired ..,c.short,shift⟩
  endpoint := by
    intro p x pos _ _ pc
    cases pos with
    | exit_ _ bd => exact bd
    | inside c =>
      have range := c.range
      change x.machine.RIP=Cut.exit.pc at pc
      rw [pc] at range
      exact ((by decide : ¬ 0x405ef3 ≤ Cut.exit.pc.toNat) range.1).elim

theorem exitEnterAndSites (l : Launch) : Leg carry l .mainBack .exit ∧ SiteInterval l .mainBack (some .exit) := by
  apply InstructionFacts.SpanFacts.legAndInterval (G:=Img.instrs) (by decide) (2+armedCount l.initial.external)
  intro ds normal start
  obtain ⟨here,H,cut⟩ := start
  let t := before (argsOf (ThreadContext.capture (atPrefix l ds))) (atPrefix l ds).external []
  let x := launchThread Img.image (atPrefix l ds) l.tid (some t)
  obtain ⟨ag,run,only⟩ := admitted here
  have init : Inside l ds [] x 0 t := ⟨OutsidePrefix.start normal,by rw [List.append_nil]; rfl,.start,ag,run,by decide,.zero _⟩
  obtain ⟨call,_,_,_,_,_,_,walk,pc⟩ := replay cut here.1 (m:=x.machine.external) .start
  refine ⟨spanFacts cut here.1,x,2,rfl,⟨.start,.inside init,t,after call [],ag,run,only,?_,pc⟩,Nat.add_le_add_left cut.kernel.armedBound 2⟩
  exact InstructionFacts.LocalPath.ofPrefixes walk (fun pre lt => localCursor pre lt)

theorem exitEnter (l : Launch) : Leg carry l .mainBack .exit := (exitEnterAndSites l).1

theorem exitEnterSites (l : Launch) : SiteInterval l .mainBack (some .exit) := (exitEnterAndSites l).2

end ProvableZdr.Llama2c.Main.Cleanup.CRT
