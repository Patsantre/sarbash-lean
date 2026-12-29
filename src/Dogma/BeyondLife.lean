import Dogma.FaithSources




set_option autoImplicit false
namespace Dogma.Faith.Interval

structure Contact where
  link : Key
  actor : Person
  other : Person
  amendment : Bool
  deriving Repr, DecidableEq

structure File where
  parties : Participation
  key : Key
  start : Option (Item Key)
  stop : Option (Item Key)
  query : Item Contact
  complete : Bool
  deriving Repr, DecidableEq

def known (t : Moment) (x : Option (Item Key)) := x.filter fun e => e.time.through t

def authority (f : File) (e : Item Key) :=
  e.deal == f.parties.deal && e.what == f.key && e.uid != f.query.uid

def AtIssue (f : File) (e : Item Key) :=
  e.deal = f.parties.deal ∧ e.what = f.key ∧ e.uid ≠ f.query.uid

theorem authority_iff (f e) : authority f e=true ↔ AtIssue f e := by
  simp [authority,AtIssue,and_assoc]

def basic (f : File) :=
  f.complete && f.query.deal == f.parties.deal && f.query.what.link == f.key &&
  f.parties.field == .obligation && reciprocal f.parties f.query.what.actor f.query.what.other

def Linked (f : File) :=
  f.complete=true ∧ f.query.deal = f.parties.deal ∧ f.query.what.link = f.key ∧
  f.parties.field = .obligation ∧ Counterparts f.parties f.query.what.actor f.query.what.other

theorem basic_iff (f) : basic f=true ↔ Linked f := by
  simp [basic,Linked,Counterparts,reciprocal,and_assoc]

def beginAt (f : File) := known f.query.time f.start
def endAt (f : File) := known f.query.time f.stop

def stage (f : File) : Option Stage :=
  if basic f then
    match beginAt f, endAt f with
    | none, none => if f.query.what.amendment then none else some .forming
    | some x, none => if authority f x then
        some (if f.query.what.amendment then .varying else .performing) else none
    | some x, some y =>
      if authority f x && authority f y && x.uid != y.uid && x.time.earlier y.time &&
        !f.query.what.amendment then some .windingUp else none
    | none, some _ => none
  else none

def Alive (f : File) := (∃ x, beginAt f=some x ∧ AtIssue f x) ∧ endAt f=none

def When (f : File) : Stage → Prop
  | .forming => beginAt f=none ∧ endAt f=none ∧ f.query.what.amendment=false
  | .performing => Alive f ∧ f.query.what.amendment=false
  | .varying => Alive f ∧ f.query.what.amendment=true
  | .windingUp => ∃ x y, beginAt f=some x ∧ endAt f=some y ∧ AtIssue f x ∧ AtIssue f y ∧
      x.uid≠y.uid ∧ x.time.earlier y.time=true ∧ f.query.what.amendment=false

theorem stage_iff (f s) : stage f=some s ↔ Linked f ∧ When f s := by
  cases s <;> cases x : beginAt f <;> cases y : endAt f <;>
    cases a : f.query.what.amendment <;>
    simp [stage,x,y,a,basic_iff,authority_iff,When,Alive,and_assoc] <;>
    repeat' first | split | simp_all [basic_iff,authority_iff]

structure Opinions where
  current : Stage
  strict : Bool
  principle : Bool
  mentioned : Bool
  explained : Bool
  deriving Repr, DecidableEq

def record (f : File) (s : Stage) :=
  let c := f.parties
  let x := f.query.what.actor
  let y := f.query.what.other
  let a := Sources.reasons c s x y
  Opinions.mk s (a.principle && applies .hypothesis s) a.principle a.enumerated
    (duty c writer s x y .regard)

def assess (f : File) := (stage f).map (record f)

theorem reading (f s) (ok : stage f = some s) :
    assess f = some ⟨s,decide (s=.performing ∨ s=.varying),true,
      decide (s ≠ .varying),true⟩ := by
  obtain ⟨⟨_,_,_,c,g⟩,_⟩ := (stage_iff ..).mp ok
  have a := (Sources.principle f.parties s _ _).mpr ⟨by simp [c],g⟩
  have r : (Sources.reasons f.parties s f.query.what.actor f.query.what.other).enumerated =
      decide (s≠.varying) := by
    rw [Bool.eq_iff_iff,Sources.enumeration]
    cases s <;> simp [Sources.Among,c,g]
  have u := (duty_iff f.parties writer s _ _ .regard).mpr
    ⟨by simp [c],g,.inr ⟨.inl c,by cases s <;> simp [Covered,writer]⟩⟩
  simp only [assess,ok,Option.map,record,a,r,u]
  cases s <;> rfl

theorem hypothesis (f o) (h : assess f=some o) : o.strict=true ↔ Alive f := by
  cases g : stage f with
  | none => simp [assess,g] at h
  | some s =>
    rw [reading f s g] at h
    cases h
    obtain ⟨_,m⟩ := (stage_iff ..).mp g
    cases s with
    | performing | varying => exact iff_of_true rfl m.1
    | forming => simp [Alive,m.1]
    | windingUp =>
      obtain ⟨_,_,_,e,_⟩ := m
      simp [Alive,e]

theorem analogous (c : Participation) (s x y a) (other : c.field = .otherCivil) (detail : a≠Standard.general) :
    duty c writer s x y a=false ∧
    (duty c {writer with analogous:=true} s x y a=true ↔ Counterparts c x y) := by
  rw [←Bool.not_eq_true,duty_iff,duty_iff]
  cases s <;> simp [other,detail,writer,Covered]

end Dogma.Faith.Interval
