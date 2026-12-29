import Dogma.CreditorHarm



set_option autoImplicit false
namespace Dogma.Redress.Cooperate.Writing

structure Episode where
  refusal : Receipt.Denial
  loss : Loss
  deriving DecidableEq, Repr

def atDenial (f : Receipt.Facts) (x : Episode) : Receipt.Facts :=
  {f with scene:={f.scene with cut:=x.refusal.address.whenAt}}



def established (f : Receipt.Facts) (m : Receipt.Mode) (c : Receipt.Cause)
    (x : Episode) (t : Moment) :=
  f.statement == some x.refusal && x.refusal.address.whenAt.through f.scene.cut &&
    f.scene.cut.through t && Receipt.late (atDenial f x) m c

def Occurred (f : Receipt.Facts) (m : Receipt.Mode) (c : Receipt.Cause)
    (x : Episode) (t : Moment) :=
  f.statement = some x.refusal ∧ x.refusal.address.whenAt.through f.scene.cut = true ∧
    f.scene.cut.through t = true ∧ Receipt.Denied (atDenial f x) m ∧
      (c=.special ∨ f.ready=true ∨ f.scene.accepted=true)

theorem occurred_iff (f m c x t) : established f m c x t=true ↔ Occurred f m c x t := by
  simp [established,Occurred,Receipt.late_iff,atDenial,and_assoc]

def award (f : Receipt.Facts) (m : Receipt.Mode) (c : Receipt.Cause)
    (x : Episode) (t : Moment) (d : Defence) :=
  let start := x.refusal.address.whenAt
  if established f m c x t && !d.close.any (·.earlier start)
    then consequence (reverse f.scene.b start) t x.loss (liable .all f.scene.b t (d.atEvent start)==Evidence.yes)
    else none

theorem award_iff (f m c x t d b) :
    award f m c x t d = some b ↔
      Occurred f m c x t ∧ d.close.any (·.earlier x.refusal.address.whenAt) = false ∧
      Interest (reverse f.scene.b x.refusal.address.whenAt) t x.loss ∧
      (exempt .all f.scene.b t (d.atEvent x.refusal.address.whenAt)=.no ∨
        exempt .all f.scene.b t (d.atEvent x.refusal.address.whenAt)=.unknown ∧
        Fault.locked d.close t=true) ∧
      x.loss.id≠f.scene.b.key ∧ newDuty (reverse f.scene.b x.refusal.address.whenAt) x.loss=b := by
  unfold award
  rw [Defects.if_result,cause]
  simp [occurred_iff,burden,reverse,and_assoc,Defence.atEvent]

theorem inverted (f m c x t d b) (h : award f m c x t d=some b) :
    b.creditor=f.scene.b.debtor ∧ b.debtor=f.scene.b.creditor ∧
    b.key≠f.scene.b.key ∧ b.units=x.loss.units := by
  obtain ⟨_,_,_,_,k,rfl⟩ := (award_iff ..).mp h
  exact ⟨rfl,rfl,k,rfl⟩

theorem noPrincipal (f m c x t d b) (ok : award f m c x t d=some b)
    (accepted : f.scene.accepted=true) (paid : f.scene.transfer.what.units=f.scene.b.units) :
    (Receipt.after f.scene).openAmount=0 ∧ Receipt.hold f m=none ∧
      ∀ h stop, document f m c h stop=none := by
  obtain ⟨⟨_,atCut,_,⟨fit,_⟩,_⟩,_⟩ := (award_iff ..).mp ok
  have active : Receipt.Fit f.scene := by
    obtain ⟨p,a,q,u⟩ := fit
    refine ⟨p,a,q,?_⟩
    change f.scene.transfer.time.through x.refusal.address.whenAt=true at u
    simp only [Moment.through_iff] at u atCut ⊢
    omega
  have allowed : Receipt.possible f.scene = true :=
    (Receipt.possible_iff ..).mpr (.inl ⟨active.1,paid⟩)
  rw [Receipt.no_revival _ active accepted allowed,paid,Nat.sub_self]
  simp [Receipt.hold,accepted,document]

theorem conflict (f : Receipt.Facts) (m c) (x : Episode) (t) (d : Defence) (a y : Agent)
    (ha : a ∈ d.agents) (hy : y ∈ d.agents)
    (ra : related f.scene.b a=true) (ry : related f.scene.b y=true) (same : a.who=y.who)
    (yes : Fault.visible (Receiver.finding x.refusal.address.whenAt a.notResponsible) (Fault.record d.close t)=.yes)
    (no : Fault.visible (Receiver.finding x.refusal.address.whenAt y.notResponsible) (Fault.record d.close t)=.no) :
    award f m c x t d=none := by
  let s := x.refusal.address.whenAt
  have k : everyone f.scene.b (Fault.record (d.atEvent s).close t)
      (d.atEvent s).agents=.conflict :=
    contradictory _ _ _ (a.atEvent s) (y.atEvent s)
      (List.mem_map_of_mem (Agent.atEvent s) ha) (List.mem_map_of_mem (Agent.atEvent s) hy)
      ra ry same yes no
  have r : liable .all f.scene.b t (d.atEvent s)=.conflict := by
    simp [liable,exempt,k,Actors.hinge]
  dsimp only [s] at r
  simp [award,r,consequence]

end Dogma.Redress.Cooperate.Writing
