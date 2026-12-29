import Dogma.BothPositions
import Dogma.Reciprocal
import Dogma.Distinct


set_option autoImplicit false
namespace Dogma.Bilateral.Use

def applies (d : Deal) (p q : Person) (x : Link) :=
  x.duty.deal==d && x.duty.debtor==p && x.duty.creditor==q
def side (d : Deal) (p q : Person) (xs : List Link) := xs.filter (applies d p q)
def whole (d : Deal) (p q : Person) (xs : List Link) :=
  p != q && xs.all (fun x => applies d p q x || applies d q p x)

theorem side_iff (d p q xs x) : x ∈ side d p q xs ↔ CanAsk d q p .allDuties xs x := by
  simp [side,List.mem_filter,applies,CanAsk,demand_iff,Owes,and_assoc]

theorem separation {d p q xs} (h : whole d p q xs=true) (x : Link) :
    (x ∈ xs ↔ x ∈ side d p q xs ∨ x ∈ side d q p xs) ∧
      ¬(x ∈ side d p q xs ∧ x ∈ side d q p xs) := by
  obtain ⟨n,k⟩ := (Bool.and_eq_true ..).mp h
  have i := (bne_iff_ne ..).mp n
  have j := List.all_eq_true.mp k
  simp only [side,List.mem_filter]
  constructor
  · constructor
    · intro m
      exact ((Bool.or_eq_true ..).mp (j x m)).elim
        (fun a => .inl ⟨m,a⟩) (fun a => .inr ⟨m,a⟩)
    · exact fun h => h.elim And.left And.left
  · simp only [applies,Bool.and_eq_true,beq_iff_eq]
    rintro ⟨⟨_,⟨_,g⟩,_⟩,_,⟨_,u⟩,_⟩
    exact i (g.symm.trans u)

theorem total {d p q xs} (h : whole d p q xs=true) :
    (side d p q xs).length+(side d q p xs).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have e := ((separation h x).1.mp (by simp))
    have y := (separation h x).2
    simp [side,List.mem_filter] at e y
    have r : whole d p q xs=true := by
      simp [whole] at h ⊢
      exact ⟨h.1,h.2.2⟩
    have z := ih r
    unfold side at z ⊢
    cases a : applies d p q x <;> cases b : applies d q p x <;>
      simp [a,b] at e y ⊢ <;> omega

structure Agreement where
  version : Key
  deal : Deal
  owner : Person
  user : Person
  thing : Key
  giveID : Key
  returnID : Key
  made : Moment
  untilTime : Moment
  free : Bool
  deriving Repr, DecidableEq

def outbound (s : Agreement) : Bond :=
  ⟨s.giveID,s.deal,s.version,.agreement,s.owner,s.user,.doAct,.thing s.thing,1⟩
def inbound (s : Agreement) : Bond :=
  ⟨s.returnID,s.deal,s.version,.agreement,s.user,s.owner,.doAct,.thing s.thing,1⟩
def links (s : Agreement) : List Link := [⟨outbound s,.main⟩,⟨inbound s,.main⟩]

inductive Meaning where | object | act
  deriving DecidableEq, Repr
inductive Purpose where | useTemporarily | giveBack
  deriving DecidableEq, Repr

def different (m : Meaning) (s : Agreement) :=
  match m with
  | .object => (outbound s).object != (inbound s).object
  | .act => ((outbound s).object,Purpose.useTemporarily) != ((inbound s).object,Purpose.giveBack)

def chosen (texts : List Agreement) (a : Origin.Assembly) (s : Agreement) :=
  let people := [s.owner,s.user]
  (texts.filter fun x => x.version==a.draft)==[s] &&
    a.first==s.owner && a.second==s.user && a.rest.isEmpty && Origin.concord a &&
    Many.distinct (a.votes.map Origin.Consent.actor) &&
    a.votes.all (fun v => decide (v.actor ∈ people)) &&
    s.giveID != s.returnID && s.made.earlier s.untilTime && s.free

theorem terms {xs a s} (h : chosen xs a s=true) :
    Origin.Agreed a ∧ s.owner≠s.user ∧ s.giveID≠s.returnID ∧ s.free=true ∧
    s.made.earlier s.untilTime=true ∧ s.version=a.draft := by
  simp only [chosen,Bool.and_eq_true,beq_iff_eq,Origin.concord_iff,bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨z,l⟩,u⟩,_⟩,m⟩,_⟩,_⟩,n⟩,v⟩,p⟩ := h
  have k : s ∈ xs.filter (fun x => x.version==a.draft) := by rw [z];simp
  exact ⟨m,by rw [←l,←u];exact m.1,n,p,v,eq_of_beq (List.mem_filter.mp k).2⟩

theorem obligations {xs a s} (h : chosen xs a s=true) :
    whole s.deal s.owner s.user (links s)=true ∧
    twoSided s.deal s.owner s.user .performances (links s)=true ∧
    exchange s.deal s.owner s.user (links s) (!s.free)=false ∧
    different .object s=false ∧ different .act s=true ∧
    (links s).map (·.duty.answer) =
      [⟨s.user,s.owner,.doAct,.thing s.thing,1⟩,⟨s.owner,s.user,.doAct,.thing s.thing,1⟩] := by
  obtain ⟨_,n,_,p,_⟩ := terms h
  simp [whole,twoSided,exchange,links,outbound,inbound,applies,existsLink,n,Ne.symm n,p,
    different,Bond.answer]

end Dogma.Bilateral.Use
