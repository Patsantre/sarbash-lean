import Dogma.FaithDraft



set_option autoImplicit false
namespace Dogma.Faith.Negotiations.Interest

structure Agreement where
  close : Act
  text : Key
  offeredId : Key
  signedId : Key
  deriving Repr, DecidableEq

structure Use where
  act : Item ReadingAct
  closeId : Key
  ownAdvantage : Evidence
  deriving Repr, DecidableEq

structure File where
  c : Participation
  cut : Moment
  log : List Act
  offer : Act
  clause : Wording
  accepted : Option Agreement
  reading : Option Use
  deriving Repr, DecidableEq

def seen (f : File) := f.log.filter fun x => x.time.through f.cut

def link (f : File) (b : Act) (g : Agreement) :=
  returned f.c f.cut (seen f) f.offer b &&
  decide (g.close ∈ closes f.c f.cut (seen f)) &&
  g.text == f.clause.version && g.offeredId == f.offer.uid &&
  g.signedId == b.uid && b.time.earlier g.close.time

def Accepted (f : File) (b : Act) (g : Agreement) :=
  b ∈ seen f ∧ Here f.c f.cut b ∧ (∀ x ∈ closes f.c f.cut (seen f), b.time.through x.time=true) ∧
  signs f.offer b=true ∧ g.close ∈ seen f ∧ Here f.c f.cut g.close ∧
  g.close.what.type=.contract ∧ g.text=f.clause.version ∧ g.offeredId=f.offer.uid ∧
  g.signedId=b.uid ∧ b.time.earlier g.close.time=true

theorem link_iff (f b g) : link f b g=true ↔ Accepted f b g := by
  simp only [link,Accepted,returned,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
    visible_iff,List.all_eq_true,close_iff,and_assoc]

def contract (f : File) :=
  f.accepted.any fun g => (seen f).any fun b => link f b g

def Entered (f : File) := ∃ g b, f.accepted=some g ∧ Accepted f b g

theorem contract_iff (f) : contract f=true ↔ Entered f := by
  cases h : f.accepted with
  | none => simp [contract,Entered,h,Option.any]
  | some g =>
    simp [contract,Entered,h,Option.any,List.any_eq_true,link_iff]
    exact ⟨by rintro ⟨b,_,w⟩;exact ⟨b,w⟩,by rintro ⟨b,w⟩;exact ⟨b,w.1,w⟩⟩

def invoked (f : File) (g : Agreement) (y : Use) :=
  y.closeId == g.close.uid && later f.c f.cut g.close f.clause y.act &&
    (seen f).all fun a => a.uid != y.act.uid && a.time != y.act.time

def Invocation (f : File) (g : Agreement) (y : Use) :=
  y.closeId=g.close.uid ∧ y.act.deal=f.c.deal ∧ y.act.what.notice=f.clause.notice ∧
  y.act.what.version=f.clause.version ∧ y.act.what.writer=f.c.left ∧
  y.act.what.other=f.c.right ∧ g.close.time.earlier y.act.time=true ∧
  y.act.time.through f.cut=true ∧ ∀ a ∈ seen f, a.uid ≠ y.act.uid ∧ a.time ≠ y.act.time

theorem invoked_iff (f g y) : invoked f g y=true ↔ Invocation f g y := by
  simp [invoked,Invocation,later,List.all_eq_true,and_assoc]

def advantage (f : File) :=
  match f.accepted,f.reading with
  | some g,some y => if contract f && invoked f g y then y.ownAdvantage else Evidence.no
  | _,_ => Evidence.no

def usable (f : File) :=
  (assess f.c f.cut (seen f) true).isSome && offered f.c f.cut (seen f) f.offer f.clause

def Admissible (f : File) :=
  Account f.c f.cut (seen f) ∧ During f.c f.cut (seen f) f.offer ∧ f.offer.uid=f.clause.notice ∧
  f.offer.what.byWhom=f.c.left ∧ f.offer.what.withWhom=f.c.right ∧
  f.offer.what.type=.text f.clause.version

theorem usable_iff (f) : usable f=true ↔ Admissible f := by
  have q : (assess f.c f.cut (seen f) true).isSome=true ↔ Account f.c f.cut (seen f) := by
    rw [Option.isSome_iff_exists]; simp [assess_iff]
  simp only [usable,Admissible,Bool.and_eq_true,q,sent_iff]




def alternatives (f : File) (trapRequired : Bool) :=
  if usable f then some (f.clause.intention.options.bind fun h =>
    (advantage f).options.map fun a =>
      judge {writer with trapRequired:=trapRequired} f.c f.clause h (contract f) a)
  else none

def Possible (f : File) (strict : Bool) (v : Findings) :=
  ∃ xs, alternatives f strict = some xs ∧ v ∈ xs

theorem several (f strict v) : Possible f strict v ↔
    Admissible f ∧ ∃ h a, f.clause.intention.allows h=true ∧ (advantage f).allows a=true ∧
      judge {writer with trapRequired:=strict} f.c f.clause h (contract f) a = v := by
  by_cases o : usable f=true
  · simp only [Possible,alternatives,o,if_true,Option.some.injEq,←usable_iff,true_and]
    constructor
    · rintro ⟨_,rfl,h⟩
      obtain ⟨e,u,j⟩ := Joint.collect.mp h
      obtain ⟨a,g,rfl⟩ := List.mem_map.mp j
      exact ⟨e,a,(Evidence.option_iff ..).mp u,(Evidence.option_iff ..).mp g,rfl⟩
    rintro ⟨h,a,q,d,rfl⟩
    exact ⟨_,rfl,Joint.collect.mpr ⟨h,(Evidence.option_iff ..).mpr q,
      List.mem_map.mpr ⟨a,(Evidence.option_iff ..).mpr d,rfl⟩⟩⟩
  · simp [Possible,alternatives,←usable_iff,o]

theorem actualUse (f strict v) (h : Possible f strict v) (u : v.invoke=true) :
    v.trap=true ∧ Entered f ∧ ∃ g y, f.accepted=some g ∧ f.reading=some y ∧
      Invocation f g y ∧ y.ownAdvantage.allows true=true := by
  obtain ⟨_,hid,x,_,p,rfl⟩ := (several ..).mp h
  obtain ⟨w,c,rfl⟩ := (after_iff ..).mp u
  refine ⟨w,(contract_iff ..).mp c,?_⟩
  cases t : f.accepted <;> cases k : f.reading <;>
    simp [advantage,t,k,c,Evidence.allows] at p
  rename_i g y
  cases m : invoked f g y
  · simp [m,Evidence.allows] at p
  exact ⟨g,y,rfl,rfl,(invoked_iff ..).mp m,by simpa [m,Evidence.allows] using p⟩


def application (f : File) (strict hidden useIt : Bool) :=
  contract f && f.clause.ambiguous && (!strict || hidden) && useIt

theorem distinction (f : File) (h a) :
    (judge writer f.c f.clause h (contract f) a).invoke = application f true h a ∧
    (application f false h a ≠ application f true h a ↔
      Entered f ∧ f.clause.ambiguous=true ∧ h=false ∧ a=true) := by
  rw [←contract_iff]
  simp only [judge,abuse,application,beq_self_eq_true]
  cases contract f <;> cases f.clause.ambiguous <;> cases h <;> cases a <;> decide

theorem against (r c x h s y) :
    (judge r c x h s y).against=true ↔
      s=true ∧ x.ambiguous=true ∧ (r.trapRequired=true → h=true) := by
  simp [judge,interpret_iff]

def casesOfUse (f : File) (strict : Bool) :=
  if usable f then some (f.clause.intention.options.bind fun h =>
    (advantage f).options.map fun a => application f strict h a) else none

theorem cases_iff (f s u) :
    (∃ xs, casesOfUse f s=some xs ∧ u ∈ xs) ↔
    Admissible f ∧ ∃ h a, f.clause.intention.allows h = true ∧ (advantage f).allows a = true ∧
      application f s h a = u := by
  by_cases g : usable f=true
  · simp only [casesOfUse,g,if_true,Option.some.injEq,←usable_iff,true_and]
    constructor
    · rintro ⟨_,rfl,m⟩
      obtain ⟨h,o,n⟩ := Joint.collect.mp m
      obtain ⟨a,p,rfl⟩ := List.mem_map.mp n
      exact ⟨h,a,(Evidence.option_iff ..).mp o,(Evidence.option_iff ..).mp p,rfl⟩
    rintro ⟨h,a,q,d,rfl⟩
    exact ⟨_,rfl,Joint.collect.mpr ⟨h,(Evidence.option_iff ..).mpr q,
      List.mem_map.mpr ⟨a,(Evidence.option_iff ..).mpr d,rfl⟩⟩⟩
  · simp [casesOfUse,←usable_iff,g]

end Dogma.Faith.Negotiations.Interest
