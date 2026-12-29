import Dogma.FutureExclusive





set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace Dogma.Cession.Prospect.Named.General

inductive Form where
  | intact
  | money
  | divisible (subject : Right) (established : Evidence)
  deriving Repr,DecidableEq

def fits (x : Sale) (z : Account) (n : Nat) : Form → Bool
  | .intact => z.credited==0 && n==x.right.b.units
  | .money => onMoney x.right.b
  | .divisible r q => r==x.right && q==.yes && x.right.b.conduct==.doAct

def Fits (x : Sale) (z : Account) (n : Nat) : Form → Prop
  | .intact => z.credited=0 ∧ n=x.right.b.units
  | .money => x.right.b.conduct=.doAct ∧ ∃ i,x.right.b.object=.money i
  | .divisible r q => r=x.right ∧ q=.yes ∧ x.right.b.conduct=.doAct

theorem fits_iff (x z n f) : fits x z n f=true ↔ Fits x z n f := by
  cases f <;> cases k : x.right.b.object <;> simp [fits,Fits,onMoney,k,and_assoc]

def recorded (a : Agreement) (x : Sale) (t seen : Moment) (ps : Live.Payments) :=
  whenAt a x x.born==some t && t.through seen && a.seller != a.buyer &&
  a.buyer != x.right.b.debtor && covers {seller:=a.seller} x &&
  Trace.ordered ps && ps.all (fun p => p.uid != a.id && p.time != t && p.time.through seen &&
    decide (p.time.earlier t=true → x.born.earlier p.time=true ∧ x.right.b.direct p=true))

def Recorded (a : Agreement) (x : Sale) (t seen : Moment) (ps : Live.Payments) :=
  whenAt a x x.born=some t ∧ t.through seen=true ∧ a.seller≠a.buyer ∧
    a.buyer≠x.right.b.debtor ∧ Within {seller:=a.seller} x ∧ Trace.Admissible ps ∧
    ∀ p∈ps, p.uid≠a.id ∧ p.time≠t ∧ p.time.through seen=true ∧
      (p.time.earlier t=true → x.born.earlier p.time=true ∧ Qualifies x.right.b p)

theorem records (a x t seen ps) : recorded a x t seen ps=true ↔ Recorded a x t seen ps := by
  simp only [recorded,Recorded,covers_iff,Trace.ordered_iff,List.all_eq_true,direct_iff,and_assoc,
    Bool.and_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq]

def account (a : Agreement) (x : Sale) (t seen : Moment) (ps : Live.Payments) (f : Form) (n : Nat) :=
  let z := balance x.right.b t ps
  if recorded a x t seen ps && fits x z n f then some z else none

theorem recognized (a x t seen ps f n z) :
    account a x t seen ps f n=some z ↔
    Recorded a x t seen ps ∧ Fits x z n f ∧
    ∃ k,Received x.right.b t ps k ∧ Balances x.right.b.units k z := by
  simp only [account,←balance_iff,←records,←fits_iff]
  split
  · rename_i h
    obtain ⟨u,v⟩ := Bool.and_eq_true _ _ |>.mp h
    exact ⟨fun e => by cases e;exact ⟨u,v,rfl⟩,fun b => congrArg some b.2.2⟩
  · rename_i h
    exact ⟨fun g => by contradiction,fun ⟨u,v,w⟩ =>
      False.elim (h ((Bool.and_eq_true ..).mpr ⟨u,by rwa [w]⟩))⟩

theorem currency (a x t seen ps n) :
    account a x t seen ps .money n=Live.assess a x t seen ps := by
  have g : (recorded a x t seen ps && onMoney x.right.b)=Live.valid a x t seen ps := by
    simp only [recorded,Live.valid,Bool.and_assoc]
    rw [Bool.and_comm (onMoney x.right.b) (Trace.ordered ps && _)]
    simp only [Bool.and_assoc]
  simp only [account,fits,g,Live.assess]

def transfer (f : At) (a : Agreement) (d : Description) (xs : List Sale) (x : Sale)
    (v : Choice) (cut seen : Moment) (ok c : Bool) (ps : Live.Payments)
    (form : Form) (n : Nat) : Option Outcome := do
  if frozen a d xs x v seen f then
    let w ← current a d (list xs f) x v cut seen ok c
    let z ← account a x w.acquired.date seen ps form n
    let part ← change (Live.remaining x z).right (Live.convey a x w.acquired.date n) cut ok
    some {w with part:=part}
  else none

theorem money (f a d xs x v cut seen ok c ps n) :
    transfer f a d xs x v cut seen ok c ps .money n=take f a d xs x v cut seen ok c ps n := by
  simp only [transfer,currency,take,Live.quota]

theorem transmitted (f a d xs x v cut seen ok c ps form n u) :
    transfer f a d xs x v cut seen ok c ps form n=some u ↔
    Fixed a d xs x v seen f ∧
    ∃ w z,current a d (list xs f) x v cut seen ok c=some w ∧
      account a x w.acquired.date seen ps form n=some z ∧
      Change (Live.remaining x z).right (Live.convey a x w.acquired.date n) cut ok u.part ∧
      u.atStart=w.atStart ∧ u.acquired=w.acquired := by
  simp only [transfer,←frozen_iff]
  split
  · rename_i e
    simp only [e,true_and,bind,Option.bind_eq_some,←change_iff,Option.some.injEq]
    constructor
    · rintro ⟨w,k,z,q,b,j,rfl⟩
      exact ⟨w,z,k,q,j,rfl,rfl⟩
    rintro ⟨w,z,k,q,b,s,t⟩
    exact ⟨w,k,z,q,u.part,b,by cases u;simp_all⟩
  · rename_i e
    simp [e]

end Dogma.Cession.Prospect.Named.General
