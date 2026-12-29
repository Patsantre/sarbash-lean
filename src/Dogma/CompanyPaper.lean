import Dogma.Verification





set_option autoImplicit false
namespace Dogma.Verification.Company

structure Office where
  firm : Person
  manager : Person
  start : Moment
  stop : Option Moment
  deriving Repr, DecidableEq

structure Grant where
  document : Key
  creditor : Person
  firm : Bool
  specialForm : Bool
  forReceipt : Bool
  debt : Bond
  representative : Person
  signatory : Person
  signed : Moment
  posts : List Office

  expires : Option Moment

  endVisible : Bool := true
  deriving Repr, DecidableEq

def director (g : Grant) (o : Office) :=
  o.firm==g.creditor && o.manager==g.signatory && o.start.through g.signed &&
  o.stop.all g.signed.earlier

def Competent (g : Grant) :=
  ∃ o∈g.posts, o.firm=g.creditor ∧ o.manager=g.signatory ∧ o.start.through g.signed=true ∧
    ∀ d, o.stop=some d → g.signed.earlier d=true

theorem director_iff (g : Grant) :
    g.posts.any (director g)=true ↔ Competent g := by
  have h (o : Office) :
      o.stop.all g.signed.earlier=true ↔ ∀ d, o.stop=some d → g.signed.earlier d=true := by
    cases o.stop <;> simp
  simp [director,Competent,List.any_eq_true,h,and_assoc]


def ordinary (g : Grant) (p : Presentation) :=
  g.firm && !g.specialForm && g.creditor==p.bond.creditor &&
    g.debt==p.bond && g.forReceipt && g.representative==p.named &&
    p.bond.debtor != p.bond.creditor && p.named != p.bond.creditor &&
    p.named != p.bond.debtor && p.form==.simple && g.signed.through p.time

def Scope (g : Grant) (p : Presentation) :=
  g.firm=true ∧ g.specialForm=false ∧ g.creditor=p.bond.creditor ∧
    g.debt=p.bond ∧ g.forReceipt=true ∧ g.representative=p.named ∧
    p.bond.debtor≠p.bond.creditor ∧ p.named≠p.bond.creditor ∧
    p.named≠p.bond.debtor ∧ p.form=.simple ∧ g.signed.through p.time=true

theorem ordinary_iff (g p) : ordinary g p=true ↔ Scope g p := by
  simp [ordinary,Scope,and_assoc]

def issued (g : Grant) (p : Presentation) (genuine : Bool) :=
  ordinary g p && p.managerSigned && genuine && g.posts.any (director g)

theorem form_iff (g p genuine) :
    issued g p genuine=true ↔ Scope g p ∧ p.managerSigned=true ∧ genuine=true ∧ Competent g := by
  simp only [issued,Bool.and_eq_true,ordinary_iff,director_iff,and_assoc]

def active (g : Grant) (p : Presentation) (d : Moment) (sig : Bool) :=
  issued g p sig && p.time.through d && g.expires.all d.earlier

theorem active_iff (g p d sig) :
    active g p d sig=true ↔ Scope g p ∧ p.managerSigned=true ∧ sig=true ∧ Competent g ∧
      p.time.through d=true ∧ ∀ k, g.expires=some k → d.earlier k=true := by
  simp only [active,form_iff,Bool.and_eq_true,and_assoc]
  cases g.expires <;> simp

structure Notice where
  document : Key
  entry : Item Confirmation
  deriving Repr, DecidableEq

def relevant (g : Grant) (xs : List Notice) :=
  (xs.filter fun n => n.document==g.document && g.signed.through n.entry.time).map Notice.entry

def currentFace (g : Grant) (t : Moment) := !g.endVisible || g.expires.all t.earlier

theorem currentFace_iff (g t) : currentFace g t=true ↔
    (g.endVisible=true → ∀ u, g.expires=some u → t.earlier u=true) := by
  cases e : g.endVisible <;> cases r : g.expires <;> simp [currentFace,e,r]

def wait (g : Grant) (p : Presentation) (t : Moment) (xs : List Notice) :=
  ordinary g p && ordinaryWriting p && protectedWait p t (relevant g xs) && currentFace g t

theorem wait_iff (g p t xs) :
    wait g p t xs=true ↔ Scope g p ∧ p.managerSigned=true ∧
      Waiting p t (relevant g xs) ∧ p.ready=true ∧ currentFace g t=true := by
  simp only [wait,Bool.and_eq_true,ordinary_iff,ordinaryWriting,beq_iff_eq,delay_iff]
  constructor
  · exact fun ⟨⟨⟨s,_,z⟩,w,r⟩,a⟩ => ⟨s,z,w,r,a⟩
  exact fun ⟨s,z,w,r,a⟩ => ⟨⟨⟨s,s.2.2.2.2.2.2.2.2.2.1,z⟩,w,r⟩,a⟩

theorem reference (g xs e) :
    e ∈ relevant g xs ↔ ∃ n∈xs, n.document=g.document ∧ g.signed.through n.entry.time=true ∧
      n.entry=e := by
  simp [relevant,List.mem_map,List.mem_filter,and_assoc]
end Dogma.Verification.Company
