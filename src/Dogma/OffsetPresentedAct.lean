import Dogma.OffsetPresented
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Offset.Register.Audit.Catalog.Presented



def finding (v : Hearing.Policy) (f : Hearing.File) (r : Moment) :=
  Evidence.conclude f.availableRight.options fun existsRight =>
    existsRight && conditions v f r

theorem finding_iff (v f r) :
    finding v f r=.yes ↔ f.availableRight=.yes ∧ Text v f r := by
  rw [←conditions_iff]
  unfold finding
  cases f.availableRight <;> cases conditions v f r <;> decide

def take (i a b : Key) : Evidence → Portions.Decision → Option Change
  | .unknown, _ | .conflict, _ => none
  | .no, _ => some (.stop i)
  | .yes, .undecided => none
  | .yes, .posted n => some (.net i a b n)
  | .yes, _ => some (.stop i)

theorem take_iff (i a b u d j x y n) :
    take i a b u d=some (.net j x y n) ↔
    j=i ∧ x=a ∧ y=b ∧ u=.yes ∧ d=.posted n := by
  cases u <;> cases d <;> simp [take,eq_comm]

def present (p : Policy) (y : Ledger) (e : Event) (who : Key) (c : Copy) (f : Hearing.File) :=
  if e.deal ≠ f.d.notice.deal ∨ f.d.notice.what.received ≠ none ∨
      f.d.notice.time.through e.time ≠ true ∨ p.law.view.early ≠ .whenReceived then none
  else if who ≠ c.text.toParty then some Change.ignored
  else if y.seen c.act then some .duplicate
  else take c.act (serial f.d.active.b) (serial f.d.passive.b)
    (finding p.law (stamped f c e) e.time)
    (Portions.decideOn p.volume (room y (encode f.d.active)) (room y (encode f.d.passive)) c.text.amount)

def Basis (p : Policy) (y : Ledger) (e : Event) (who : Key) (c : Copy) (f : Hearing.File)
    (i a b n : Nat) :=
  e.deal=f.d.notice.deal ∧ f.d.notice.what.received=none ∧
  f.d.notice.time.through e.time=true ∧ p.law.view.early=.whenReceived ∧
  who=c.text.toParty ∧ y.seen c.act=false ∧ i=c.act ∧
  a=serial f.d.active.b ∧ b=serial f.d.passive.b ∧
  f.availableRight=.yes ∧ Text p.law (stamped f c e) e.time ∧
  Portions.Valid p.volume (room y (encode f.d.active)) (room y (encode f.d.passive)) c.text.amount n

theorem present_iff (p y e who c f i a b n) :
    present p y e who c f=some (.net i a b n) ↔ Basis p y e who c f i a b n := by
  unfold present Basis
  split
  · rename_i bad
    constructor
    · intro h; contradiction
    · rintro ⟨t,r,l,o,_⟩; simp [t,r,l,o] at bad
  rename_i good
  simp at good
  obtain ⟨d,h,r,g⟩ := good
  by_cases addr : who=c.text.toParty <;> cases z : y.seen c.act <;>
    simp [addr,z,take_iff,Portions.posted_iff,finding_iff,d,h,r,g,and_assoc]
  intros; rfl


theorem old_iff (p : Policy) (y : Ledger) (e : Event) (who : Key) (c : Copy)
    (f : Hearing.File) (i a b n : Nat) (fit : checked f=true)
    (paper : c.text=f.d.notice.what) (act : c.act=f.d.notice.uid)
    (once : p.law.view.early=.whenReceived) :
    decideAct p y e (copyOf f c) who (caseFile f)=some (.net i a b n) ↔
    present p y e who c f=some (.net i a b n) ∧ OtherSide p.law (stamped f c e) e.time := by
  have copy : (copyOf f c).text=(caseFile f).d.notice.what := by
    change statement f c.text=statement f f.d.notice.what
    rw [paper]
  have eq : stamped (caseFile f) (copyOf f c) (action e)=
      stamped (caseFile f) (copyOf f c) e := by
    unfold stamped; rw [(eventTime e).2.1]
  have permit := permission p.law f c e fit paper
  rw [eq,other_iff _ _ _ once (show (stamped f c e).d.notice.what.received=some e.time from rfl)] at permit
  rw [Mandate.net_iff,Mandate.Founded,permit,Served,present_iff]
  have idok : (copyOf f c).act=(caseFile f).d.notice.uid := act
  simp only [Basis,and_iff_right idok,and_iff_right copy,true_and,and_assoc]
  change e.deal=f.d.notice.deal ∧ f.d.notice.what.received=none ∧
      f.d.notice.time.through e.time=true ∧ who=c.text.toParty ∧
      y.seen c.act=false ∧ p.law.view.early=.whenReceived ∧ i=c.act ∧
      a=serial f.d.active.b ∧ b=serial f.d.passive.b ∧
      f.availableRight=.yes ∧ Text p.law (stamped f c e) e.time ∧
      OtherSide p.law (stamped f c e) e.time ∧
      Portions.Valid p.volume (room y (encode f.d.active)) (room y (encode f.d.passive)) c.text.amount n ↔ _
  simp only [once,true_and,and_assoc,and_comm,and_left_comm]

end Dogma.Offset.Register.Audit.Catalog.Presented
