import Dogma.ReturnedPowerTests
import Dogma.DoubtHistory
set_option autoImplicit false
namespace Dogma.Alternative.Returned.Negative

theorem blocked (v : View) (a : Case) (t : Moment) (e : Event)
    (all : ∀ i ∈ a.acts, i.mode=.abstain)
    (later : a.deadline.earlier e.time=true)
    (away : holder v.reading a≠a.d) (only : v.after=.performance) :
    can v a t e=false := by
  have no : e.time.through a.deadline=false := by
    apply Bool.eq_false_iff.mpr
    intro h
    simp only [Moment.before_iff,Moment.through_iff] at h later
    omega
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨_,_,_,_,who,_,i,_⟩ := (can_iff ..).mp h
  simp [beforeChoice,passes,no,away] at who
  have n := Optional.Menu.noDelivery v a t e no who (all _ i) only
  simp [h] at n

def tell (a : Case) (i : Act) (t : Moment) (key : Key) : Event :=
  ⟨key,a.deal,t,⟨a.debt,a.d,i,.oral a.k false⟩⟩

theorem spoken (v a t xs i key)
    (may : maySelect v a t xs a.d i=true) (words : v.after=.expression)
    (neg : i.mode=.abstain) (ord : Trace.Admissible (xs++[tell a i t key])) :
    result v a t (xs++[tell a i t key])=some (.claim (owes a i)) := by
  obtain ⟨⟨ok,beg,_,dates⟩,none,who,act⟩ := (may_iff ..).mp may
  have yes : can v a t (tell a i t key)=true := by
    simp [can,tell,who,Moment.inside,beg,show t.through t=true from by simp [Moment.through],
      one,ok,act,form,said,words,target]
  have win := (first_iff _ _ _ _ _ ord).mp (next xs none yes)
  have dates' : (xs++[tell a i t key]).all coherent=true := by
    suffices h : ∀ ys : List Event, ys.all coherent=true →
        (ys++[tell a i t key]).all coherent=true from h xs dates
    intro ys
    induction ys with
    | nil => intro _; rfl
    | cons y ys ih =>
      simp only [List.cons_append,List.all_cons,Bool.and_eq_true]
      exact fun h => ⟨h.1,ih h.2⟩
  refine (claim_iff ..).mpr ⟨_,⟨ok,beg,ord,dates'⟩,win,?_,rfl⟩
  rintro ⟨y,_,_,_,_,_,_,d,_,qual,_⟩
  have q : i.mode=.doAct := qual.2.2.1.2.2.1
  simp [neg] at q

def other : Act := ⟨.abstain,.shop 1 6,1⟩
def terms := {third with acts:=[refrain,other]}
def note := tell terms other cut 77
def decree : Optional.Text := ⟨terms,.doubt,false⟩

theorem both :
    maySelect {} terms cut [] 10 refrain=true ∧ maySelect {} terms cut [] 10 other=true ∧
    can {} terms cut note=false ∧ can {after:=.expression} terms cut note=true ∧
    Optional.Doubt.examine decree {} cut [note]=.applied (.decided (.selectOne 10)) ∧
    Optional.Doubt.examine decree {after:=.expression} cut [note]=
      .applied (.decided (.claim (owes terms other))) ∧
    result {after:=.expression} terms cut [tell terms refrain cut 77]=
      some (.claim (owes terms refrain)) := by
  repeat' first | apply And.intro | rfl
end Dogma.Alternative.Returned.Negative
