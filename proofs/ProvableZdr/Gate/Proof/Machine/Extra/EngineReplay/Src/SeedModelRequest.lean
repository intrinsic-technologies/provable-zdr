import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedModelKey
import ProvableZdr.Gate.Proof.Machine.EngineReadRequest
import ProvableZdr.Gate.Proof.Machine.Extra

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedModelProof
open Spec Spec.Gate Contracts.Reply

/-- Both parser witnesses run on the same complete record list and the unique secret. -/
def Parsed (secret : ByteArray) (frames : List Frame) (keys : Keys) (rest : List Frame)
    (weights : ByteArray) : Prop :=
  ∃ kw afterLoad, Loaded (some secret) kw keys frames afterLoad ∧
    chunkLoop kw keys chunkCount afterLoad = some (rest,weights)

private theorem loadedAppend {g kw keys cs rest} (l : Loaded g kw keys cs rest) (suffix : List Frame) :
    Loaded g kw keys (cs ++ suffix) (rest ++ suffix) := by
  obtain ⟨a,mid,ld,sk,ghost,attest,load,opened⟩ := l
  exact ⟨a,mid ++ suffix,ld,sk,ghost,fun R => by simpa using attest (suffix ++ R),
    fun key R => by simpa using load key (suffix ++ R),opened⟩

theorem packet {g kw keys cs afterLoad afterWeights weights} (l : Loaded g kw keys cs afterLoad)
    (loop : ∀ R, chunkLoop kw keys chunkCount (afterLoad ++ R) = some (afterWeights ++ R,weights))
    {h : List Edge} (wit : ∀ sk, g = some sk → Wit h sk) {all suffix} (frames : all = cs ++ suffix) :
    ∃ sk, Wit h sk ∧ Parsed sk all keys (afterWeights ++ suffix) weights := by
  obtain ⟨_,_,_,sk,ghost,_⟩ := id l
  exact ⟨sk,wit sk ghost,kw,afterLoad ++ suffix,frames ▸ ghost ▸ loadedAppend l suffix,loop suffix⟩

/-- The LOAD prefix of the dispatched records determines the weights key, the keys and
the records after the LOAD record. -/
theorem loaded_unique {g : Option ByteArray} {kw kw' : ByteArray} {keys keys' : Keys}
    {cs cs2 cs2' : List Frame} (l : Loaded g kw keys cs cs2) (l' : Loaded g kw' keys' cs cs2') :
    kw = kw' ∧ keys = keys' ∧ cs2 = cs2' := by
  obtain ⟨a, cs1, ld, sk, ghost, attest, load, opened⟩ := l
  obtain ⟨a', cs1', ld', sk', ghost', attest', load', opened'⟩ := l'
  obtain rfl : sk = sk' := Option.some.inj (ghost.symm.trans ghost')
  have first := (attest []).symm.trans (attest' [])
  simp only [List.append_nil, Option.some.injEq, Prod.mk.injEq] at first
  obtain ⟨rfl, rfl⟩ := first
  have second := (load sk []).symm.trans (load' sk [])
  simp only [List.append_nil, Option.some.injEq, Prod.mk.injEq] at second
  obtain ⟨rfl, rfl⟩ := second
  have third := opened.symm.trans opened'
  simp only [Option.some.injEq, Prod.mk.injEq] at third
  exact ⟨third.1, third.2, rfl⟩

theorem parsedUnique {secret frames k k' rest rest' w w'}
    (a : Parsed secret frames k rest w) (b : Parsed secret frames k' rest' w') :
    k = k' ∧ rest = rest' ∧ w = w' := by
  obtain ⟨kw,more,load,loop⟩ := a
  obtain ⟨kw',more',load',loop'⟩ := b
  obtain ⟨rfl,rfl,rfl⟩ := loaded_unique load load'
  exact ⟨rfl,Prod.mk.inj (Option.some.inj (loop.symm.trans loop'))⟩

theorem forkPacket {h i req weights} (request : ChildFds.ForkRequest h i req weights) :
    ∃ sk keys rest, Wit h sk ∧ Parsed sk (records (readsOf installed h)) keys rest weights ∧
      RequestPath keys i 0 rest req := by
  obtain ⟨g,keys,cs,kw,afterLoad,afterWeights,frames,wit,l,loop,path⟩ := request
  obtain ⟨suffix,all⟩ := frames .empty
  rw [ByteArray.append_empty] at all
  obtain ⟨sk,witness,bytes⟩ := packet l loop wit all
  exact ⟨sk,keys,_,witness,bytes,path suffix⟩

private theorem uniquePath {keys i n frames a b} (path : RequestPath keys i n frames a)
    (other : RequestPath keys i n frames b) : a = b := by
  induction path with
  | accept _ _ hit => cases other <;> simp_all
  | skip _ _ empty _ ih => cases other <;> simp_all
  | advance _ _ old hit _ ih => cases other <;> simp_all

/-- The two authenticated parses of the same fork cut select one request and checkpoint. -/
theorem sameForkRequest {h i req w req' w'} (a : ChildFds.ForkRequest h i req w)
    (b : ChildFds.ForkRequest h i req' w') : req = req' ∧ w = w' := by
  obtain ⟨sk,keys,rest,key,model,path⟩ := forkPacket a
  obtain ⟨sk',keys',rest',key',model',path'⟩ := forkPacket b
  cases witnessUnique key key'
  obtain ⟨rfl,rfl,same⟩ := parsedUnique model model'
  exact ⟨uniquePath path path',same⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedModelProof

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser

theorem forkRequestUniqueAtSource {h s w pre tail i req weights req' weights'}
    (_ : Invariant installed h s w) (_ : SourceFacts h s) (_ : h = pre ++ tail)
    (a : ChildFds.ForkRequest pre i req weights) (b : ChildFds.ForkRequest pre i req' weights') :
    req = req' ∧ weights = weights' := SeedModelProof.sameForkRequest a b

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
