import Dogma.OffsetProtected
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Dogma.Offset.Register.Audit.Dates.Roles



structure Title where
  b : Bond
  term : Term
  expiry : Option Moment
  bars : List Stop
  fungible : Bool
  deriving Repr, DecidableEq

def title (a : Claim) : Title := ⟨a.b,a.term,a.expiry,a.bars,a.fungible⟩

def Title.asActive (t : Title) (g : Grounds) : Claim :=
  ⟨t.b,t.term,g.special t.b t.term,t.expiry,t.bars,t.fungible⟩

structure Index where
  rights : Key → Option Title
  born : Key → Option Moment
  acts : Key → Option Hearing.File
  copies : Key → Option Copy

def index (r : Registry) : Index :=
  ⟨fun k => (r.rights k).map title,r.born,r.acts,r.copies⟩





def encode (g : Grounds) (f : Hearing.File) :=
  {f with d:={f.d with passive:=(title f.d.passive).asActive g}}

def register (g : Grounds) (r : Index) : Registry :=
  ⟨fun k => (r.rights k).map (fun a => a.asActive g),r.born,
   fun k => (r.acts k).map (encode g),r.copies⟩

def Filed (r : Index) (a : Claim) (t : Moment) :=
  r.rights a.b.key=some (title a) ∧ r.born a.b.key=some t ∧
  ∀ u, a.term=.on u → t.through u=true

theorem constantTitle (r a b x y) (one : Filed r a x) (two : Filed r b y)
    (same : a.b.key=b.b.key) :
    title a=title b ∧ x=y := by
  obtain ⟨p,q,_⟩ := one
  rw [same] at p q
  exact ⟨Option.some.inj (p.symm.trans two.1),Option.some.inj (q.symm.trans two.2.1)⟩

theorem indexed (g : Grounds) (r : Index) (a : Claim) (t : Moment) :
    Recorded (register g r) ((title a).asActive g) t ↔ Filed r a t := by
  change ((r.rights a.b.key).map (fun k => k.asActive g)=some ((title a).asActive g) ∧
    r.born a.b.key=some t ∧ ∀ u, a.term=.on u → t.through u=true) ↔ _
  apply and_congr_left
  intro _
  cases r.rights a.b.key with
  | none => simp
  | some b =>
    change some (b.asActive g)=some ((title a).asActive g) ↔ some b=some (title a)
    simp only [Option.some.injEq]
    exact ⟨fun k => congrArg title k,fun k => congrArg (fun u => u.asActive g) k⟩

theorem active (g f) (fit : Sound g f) : (title f.d.active).asActive g=f.d.active := by
  simp only [Title.asActive,title,←fit.2.1]

theorem identical (g r f) (fit : Sound g f) :
    (Recorded (register g r) (encode g f).d.active f.bornActive ∧
     Recorded (register g r) (encode g f).d.passive f.bornPassive) ↔
      Filed r f.d.active f.bornActive ∧ Filed r f.d.passive f.bornPassive := by
  have a := indexed g r f.d.active f.bornActive
  rw [active _ _ fit] at a
  exact and_congr a (indexed ..)

theorem twoRoles (g r f h) (p : Sound g f) (q : Sound g h)
    (one : Filed r f.d.passive f.bornPassive) (two : Filed r h.d.active h.bornActive)
    (key : f.d.passive.b.key=h.d.active.b.key) :
    title f.d.passive=title h.d.active ∧ f.bornPassive=h.bornActive ∧
    (encode g f).d.passive=(encode g h).d.active ∧
    h.d.active.permittedEarly=g.special f.d.passive.b f.d.passive.term ∧
    ((g.defer=true ∧ g.setting h.d.active.b.key=none ∧ f.canPrepay=false) ∨
    ∃ x, g.setting h.d.active.b.key=some x ∧ x.claim=h.d.active.b ∧
      (f.canPrepay=true ↔ Early.right g.trade .illustration x=.yes)) := by
  obtain ⟨same,time⟩ := constantTitle _ _ _ _ _ one two key
  have eq : f.d.passive.b=h.d.active.b := congrArg Title.b same
  refine ⟨same,time,?_,by rw [eq,show f.d.passive.term=h.d.active.term from congrArg Title.term same];exact q.2.1,?_⟩
  · change (title f.d.passive).asActive g=h.d.active
    rw [same,active _ _ q]
  rw [←key,p.1]
  rcases p.2.2 with w|⟨x,c,d,_,b⟩
  · exact Or.inl w
  exact Or.inr ⟨x,c,d.trans eq,b⟩

end Dogma.Offset.Register.Audit.Dates.Roles
