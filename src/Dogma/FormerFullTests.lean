import Dogma.FormerFullRead
import Dogma.OpenLetterTests

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2400000
namespace Dogma.Cession.Mail.WithoutLetter.Common.FormerFull.Trials
open Outcomes Bank.Remainder Common.Tests
open Original.Examples (denied)

def sale : NoticeRisk.Subject.Passing :=
  ⟨goods.right,m,.agreement ⟨21,31,true,true,73⟩,true⟩
def pay (n : Nat) (who := 21) (t := post) (id := 104) : Item Delivery :=
  ⟨id,61,t,⟨41,11,who,.thing 8,n⟩⟩
def early := notice 21 Tests.first
def newEarly := notice 31 Tests.first
def contract := {note with offered:=.contract}
def postbox (ls : List Letter) (ps : List Paper := []) (i := Evidence.unknown) :
    NoticeRisk.Post := ⟨i,ls,ps⟩
def test (ls : List Letter) (n := 73) (ps : List Paper := []) (i := Evidence.unknown) :=
  file sale (postbox ls ps i) cut [pay n]
def close (q : Case) := Original.addMail q q.mail
def targetCase := test [early]
def tied := test [fresh,former]
def dueLater := {sale with r:={sale.r with terms:=⟨later,none,none⟩}}

theorem mainOne : One sale (postbox [early]) cut (pay 73) :=
  (checkOne_iff ..).mp rfl

theorem main :
    targetCase = {series (.thing 8) 73 [early] with inventory:=.unknown} ∧
    One sale (postbox [early]) cut (pay 73) ∧
    Original.read targetCase = none ∧
    Common.read (close targetCase) = denied ∧
    decideCase targetCase = denied ∧
    read targetCase = denied ∧
    common targetCase Version.amount = some 73 ∧
    common targetCase Version.waiting = some (some false) ∧
    common targetCase Version.proved = none ∧
    NoticeRisk.Subject.Known.oldPay sale (postbox [early]) (pay 73) = true := by
  refine ⟨rfl,mainOne,rfl,rfl,rfl,?_,?_,?_,?_,rfl⟩
  · rw [← decideCase_eq]; rfl
  · exact ((full_payment mainOne (by decide)).1).mpr ((NoticeRisk.prior_iff ..).mpr rfl)
  · rw [waiting_iff ((check_iff targetCase m).mp rfl),live_iff ((check_iff targetCase m).mp rfl)]
    exact ⟨by decide,.inl ((Demand.old_iff ..).mp rfl)⟩
  · rfl

theorem all73 (b : Box) (p : Schedule) (g : Original.Completion targetCase m b)
    (s : Consistent b p) :
    ∃ v, OnCourse targetCase m b p v ∧ v ∈ versions targetCase ∧
      figures v.book = (31,73,0,0,73) ∧ v.book.log = [⟨pay 73,0⟩] ∧
      v.received = true ∧ v.earlier = true ∧ v.former = true ∧
      some v.reply = denied := by
  have h := (check_iff targetCase m).mp rfl
  obtain ⟨v,k,i⟩ := exists_version h g s
  have o := main.2.2.2.2.2.1
  have rep : some v.reply = denied := by
    obtain ⟨u,c,r⟩ := (read_iff h _).mp o b g p s
    cases Option.some.inj (c.symm.trans k.2.2.1)
    exact ((inquiry_iff ..).mpr k.2.2.2.1).symm.trans ((inquiry_iff ..).mpr r)
  have prior := (inherited g cut).2 (by rfl)
  have prev := Original.original g ((Demand.old_iff ..).mp rfl)
  refine ⟨v,k,i,?_,?_,k.2.2.2.2.1.mpr ((notified ..).mp ((itself b cut m).1 prior)),
    k.2.2.2.2.2.1.mpr ((Fiction.prior_iff ..).mp prior),k.2.2.2.2.2.2.1.mpr prev,rep⟩
  all_goals
    have dates : datesIn b post [m] = true := by
      rw [chainDates]; simpa using Original.before (u:=post) g.2.2.2.1 rfl
    let u := Fiction.opened sale.r m
    have z : discharge (p post) u (pay 73) = 0 := by
      have j := (s post m).1 ((inherited g post).2 (by rfl))
      simp only [discharge,addressee,u,Fiction.opened,pay,target,last,j,if_true]
      rfl
    have c := k.2.2.1
    change (if false || !datesIn b post [m] then none else some
      (Outcomes.append ⟨u,[]⟩ (pay 73) (consume (p post) u (pay 73)))) = some v.book at c
    rw [dates] at c
    have l : Outcomes.append ⟨u,[]⟩ (pay 73) (consume (p post) u (pay 73)) = v.book :=
      Option.some.inj c
    rw [← l]
    simp only [figures,Outcomes.append,consume,z]
    rfl


def noLetters (t) := file sale emptyPost t []
def riskAt (t : Moment) (ls : List Letter) :=
  (NoticeRisk.Subject.inspect sale t (postbox ls [] .yes)).map (·.bearer)

theorem boundary :
    check (noLetters ⟨3,0⟩) = none ∧
    check (noLetters m.date) = some m ∧
    read (noLetters m.date) = some ⟨m,11,31,.thing 8,false,.decided true none⟩ ∧
    common (noLetters m.date) Version.amount = some 73 ∧
    common (noLetters m.date) Version.exposure = some (some 31) ∧
    riskAt m.date [] = none ∧ riskAt ⟨3,2⟩ [] = some (some 31) ∧
    riskAt Tests.first [newEarly] = none ∧
    riskAt post [newEarly] = some none ∧
    read (file sale (postbox [newEarly] [] .yes) Tests.first []) = pending ∧
    common (file sale (postbox [newEarly]) Tests.first []) Version.received = some true ∧
    common (file sale (postbox [newEarly]) Tests.first []) Version.earlier = none ∧
    read (file sale (postbox [early] [] .yes) Tests.first []) = denied ∧
    read (noLetters cut) = key (.decided true none) ∧
    decideCase (file sale (postbox [] [contract] .yes) cut []) = key (.decided false none) ∧
    decideCase (file dueLater (postbox [early]) cut [pay 73]) =
      some ⟨m,11,31,.thing 8,false,.decided false (some .excluded)⟩ := by
  repeat' first | apply And.intro | rfl

def byOld (ls : List Letter) (n := 73) := decideCase (test ls n)
def decided (ls : List Letter) (n := 73) (ps : List Paper := []) :=
  decideCase (test ls n ps .yes)

theorem orders :
    byOld [early] = denied ∧ byOld [early,fresh] = denied ∧
    byOld [newEarly] = none ∧ byOld [newEarly,former] = denied ∧
    byOld [newEarly,notice 21 cut] = denied ∧
    byOld [former] = none ∧ byOld [notice 21 cut] = none ∧
    decided [former] = none ∧ decided [notice 21 cut] = key .settled ∧
    decided [] = key .settled ∧ decided [newEarly] = pending ∧
    byOld [former] 19 = denied ∧ byOld [notice 21 cut] 19 = denied ∧
    byOld [early] 90 = denied ∧ decided [former] 90 = none ∧
    decided [] 19 = key (.decided true none) ∧
    decided [fresh] 19 = pending ∧ decided [fresh] 73 = none ∧
    decided [fresh] 73 [contract] = none ∧
    lower tied m = 0 ∧ upper tied m = 73 ∧
    lower (test [former] 19) m = 54 ∧ upper (test [former] 19) m = 73 ∧
    balances tied = [some (0,0,73,0),some (73,0,0,73)] ∧
    balances (test [early,fresh]) = [some (73,0,0,73)] := by
  repeat' first | apply And.intro | rfl

def docs (p : Paper) := decided [newEarly] 73 [p]

theorem evidence :
    docs note = cleared ∧ docs contract = cleared ∧
    docs {contract with offered:=.other} = cleared ∧
    docs {note with signer:=31} = pending ∧ docs {contract with establishes:=false} = pending ∧
    docs {contract with arrived:=later} = pending ∧ docs {contract with arrived:=⟨3,0⟩} = pending ∧
    docs {contract with toParty:=12} = pending ∧ docs {note with about:={m with id:=100}} = pending ∧
    decided [early] 73 [contract] = denied ∧
    decided [] 19 [contract] = key (.decided false none) ∧
    lower (test [] 19 [contract] .yes) m = 54 ∧
    decideCase (test [newEarly] 73 [contract]) = none ∧
    common (test [newEarly] 73 [contract]) Version.waiting = some (some false) ∧
    common (test [newEarly] 73 [contract]) Version.amount = some 73 ∧
    common (test [newEarly]) Version.waiting = none ∧
    common (test [newEarly]) Version.amount = some 73 ∧
    common (test [former] 19) Version.amount = none ∧
    common (test [former] 19) Version.waiting = some (some false) := by
  repeat' first | apply And.intro | rfl

def invalid (l : Letter) := decideCase (test [l] 19 [] .yes)
def silent := key (.decided true none)
def oral := {early with written:=false}

theorem refused :
    invalid oral = silent ∧ invalid {early with reached:=none} = silent ∧
    invalid {early with reached:=some later} = silent ∧
    invalid {early with fromParty:=9} = silent ∧ invalid {early with addressed:=12} = silent ∧
    invalid {early with names:=32} = silent ∧ invalid {early with specific:=false} = silent ∧
    invalid {early with about:={m with key:=42}} = silent ∧
    invalid {early with sent:=⟨3,0⟩} = silent ∧
    invalid {early with sent:=post} = none ∧
    byOld [early,{early with sent:=post}] = none ∧
    decideCase (test [early] 73 [] .conflict) = none ∧
    decideCase (test [early] 73 [] .no) = denied ∧
    check (file {sale with permission:=false} emptyPost cut []) = none ∧
    check (file {sale with cause:=.agreement ⟨21,31,true,true,72⟩} emptyPost cut []) = none ∧
    check (file sale emptyPost cut [pay 73 21 m.date]) = none ∧
    check (file sale emptyPost cut [pay 73 21 post 101]) = none ∧
    check (file sale emptyPost cut [{pay 73 with deal:=62}]) = none ∧
    check (file sale emptyPost cut [pay 19 21 cut,pay 73]) = none ∧
    check {targetCase with moves:=targetCase.moves ++
      [⟨105,61,cut,.pass {m with id:=105,date:=cut,old:=31,next:=32}
        (.agreement ⟨31,32,true,true,73⟩) true⟩]} = none := by
  repeat' first | apply And.intro | rfl

def two (ls : List Letter) (n who : Nat) :=
  file sale (postbox ls) cut [pay 19,pay n who cut 105]
def before (ls : List Letter) := file sale (postbox ls) cut [pay 19 21 ⟨7,0⟩ 102,pay 73]

theorem previous19 :
    Original.read (Original.Examples.two 54) = none ∧
    Original.Examples.two 54 = two [fresh,former] 54 21 ∧
    decideCase (two [fresh,former] 54 21) = denied ∧
    decideCase (two [fresh,former] 73 21) = denied ∧
    decideCase (two [fresh,former] 53 31) = denied ∧
    decideCase (two [fresh,former] 54 31) = none ∧
    lower (two [fresh,former] 54 31) m = 0 ∧ upper (two [fresh,former] 54 31) m = 19 ∧
    decideCase (two [fresh,former] 73 31) = key .settled ∧
    decideCase (file sale (postbox []) cut [pay 73 31]) = key .settled ∧
    decideCase (file sale (postbox [early]) cut [pay 73 41]) = denied ∧
    decideCase (before [early]) = denied ∧
    lower (before [early]) m = 54 ∧ upper (before [early]) m = 73 ∧
    lower (close (before [early])) m = 54 ∧ upper (close (before [early])) m = 54 ∧
    balances (before [early]) = [some (54,0,19,73)] ∧
    common (before [early]) Version.amount = none ∧
    common (before [early]) (fun v => credited 104 v.book) = some (some 0) ∧
    common (before [early]) (fun v => credited 102 v.book) = none ∧
    common (file sale (postbox [early]) cut [pay 19 31 ⟨7,0⟩ 102,pay 73])
      Version.amount = some 54 := by
  repeat' first | apply And.intro | rfl





def splitCase := two [] 54 21

theorem noReverse (n : Nat) :
    (∃ v, Possible splitCase v ∧ v.amount = n) ↔ n = 0 ∨ n = 54 ∨ n = 73 := by
  have everyRow : (versions splitCase).all (fun v =>
      decide (v.amount = 0 ∨ v.amount = 54 ∨ v.amount = 73)) = true := by rfl
  constructor
  · rintro ⟨v,i,rfl⟩
    exact of_decide_eq_true ((List.all_eq_true.mp everyRow) v ((versions_iff ..).mpr i))
  · have existsRow (k : Nat)
        (g : (versions splitCase).any (fun v => decide (v.amount = k)) = true) :
        ∃ v, Possible splitCase v ∧ v.amount = k := by
      obtain ⟨v,i,e⟩ := List.any_eq_true.mp g
      exact ⟨v,(versions_iff ..).mp i,of_decide_eq_true e⟩
    rintro (rfl|rfl|rfl) <;> exact existsRow _ rfl

theorem noSplice :
    (∃ v, Possible (test [] 19) v ∧ v.amount = 73) ∧
    (∃ v, Possible (test [] 19) v ∧ v.reply.defence = .decided true none) ∧
    ¬∃ v, Possible (test [] 19) v ∧ v.amount = 73 ∧ v.reply.defence = .decided true none := by
  have size : (versions (test [] 19)).any (fun v => decide (v.amount = 73)) = true := by rfl
  have silentRow : (versions (test [] 19)).any
      (fun v => decide (v.reply.defence = .decided true none)) = true := by rfl
  have law : (versions (test [] 19)).all
      (fun v => decide (v.amount = 73 → v.reply.defence ≠ .decided true none)) = true := by rfl
  obtain ⟨u,i,e⟩ := List.any_eq_true.mp size
  obtain ⟨w,j,k⟩ := List.any_eq_true.mp silentRow
  refine ⟨⟨u,(versions_iff ..).mp i,of_decide_eq_true e⟩,
    ⟨w,(versions_iff ..).mp j,of_decide_eq_true k⟩,?_⟩
  rintro ⟨v,g,l,a⟩
  exact (of_decide_eq_true ((List.all_eq_true.mp law) v ((versions_iff ..).mpr g))) l a

theorem threeReplies :
    let q := test [newEarly]
    let g := test [newEarly] 73 [contract]
    let r := test [newEarly,notice 21 cut]
    Original.Completion q m q.mail ∧ Original.Completion q m g.mail ∧
    Original.Completion q m r.mail ∧
    Common.read (close q) = pending ∧ Common.read (close g) = cleared ∧
    Common.read (close r) = denied ∧ decideCase q = none ∧
    decideCase g = none ∧ decideCase r = denied := by
  refine ⟨Original.first ((sequence_iff ..).mp rfl),?_,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  all_goals
    refine ⟨rfl,?_,?_,(sequence_iff ..).mp rfl,?_⟩ <;>
      simp [test,file,postbox,NoticeRisk.Post.box]

theorem provenance :
    checkOne sale (postbox [early]) cut (pay 73) = true ∧
    checkOne sale emptyPost cut (pay 73) = true ∧
    checkOne sale emptyPost cut (pay 73 31) = false ∧
    checkOne sale emptyPost cut (pay 0) = false ∧
    checkOne sale emptyPost cut (pay 73 21 m.date) = false ∧
    checkOne sale emptyPost cut (pay 73 21 later) = false ∧
    checkOne sale emptyPost cut (pay 73 21 post 101) = false ∧
    checkOne sale emptyPost cut {pay 73 with what:={(pay 73).what with giver:=12}} = false ∧
    checkOne sale emptyPost cut {pay 73 with what:={(pay 73).what with object:=.thing 9}} = false ∧
    checkOne sale emptyPost cut {pay 73 with what:={(pay 73).what with forKey:=42}} = false ∧
    checkOne sale (postbox [{early with sent:=post}]) cut (pay 73) = false ∧
    checkOne sale (postbox [early] [] .conflict) cut (pay 73) = false ∧
    checkOne {sale with permission:=false} emptyPost cut (pay 73) = false ∧
    checkOne {sale with m:={m with debtor:=12}} emptyPost cut (pay 73) = false ∧
    checkOne {sale with cause:=.agreement ⟨21,31,true,true,19⟩} emptyPost cut (pay 73) = false := by
  repeat' first | apply And.intro | rfl

theorem alreadyPaid :
    decideCase (file sale (postbox [early]) cut [pay 73 31 ⟨7,0⟩ 102,pay 73]) = key .settled ∧
    decideCase (file sale (postbox []) cut [pay 73 21 later]) = none ∧
    decideCase (file sale emptyPost cut [pay 73 21 later]) = silent ∧
    decideCase (file sale (postbox [early]) cut [{pay 73 31 with
      what:={(pay 73 31).what with giver:=12}}]) = denied ∧
    decideCase (file sale (postbox [early]) cut [{pay 73 31 with
      what:={(pay 73 31).what with object:=.thing 9}}]) = denied ∧
    decideCase (file sale (postbox [early]) cut [{pay 73 31 with
      what:={(pay 73 31).what with forKey:=42}}]) = denied ∧
    decideCase (file sale (postbox [early]) cut [pay 0 31]) = denied := by
  repeat' first | apply And.intro | rfl

end Dogma.Cession.Mail.WithoutLetter.Common.FormerFull.Trials
