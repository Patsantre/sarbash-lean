import Dogma.PactQuorumRisk

set_option autoImplicit false
namespace Dogma.Cession.Votes.PactQuorum.Tests

def base : Target :=
  ⟨301,⟨41,171,71,2,3,8,⟨5,1⟩⟩,
    ⟨⟨71,171,221,.agreement,2,3,.doAct,.money 1,120⟩,.ordinary,⟨⟨5,2⟩,none,none⟩⟩,120⟩

def cut : Moment := ⟨6,0⟩
def give (x : Target) : Mark := ⟨x,.give,x.move.old,x.move.date⟩
def takeUp (x : Target) : Mark := ⟨x,.take,x.move.next,x.move.date⟩
def vote (p : Person) (x := base) : Mark := ⟨x,.vote,p,x.move.date⟩
def signedBy (x : Target) (s : List Mark) := give x :: takeUp x :: s

def team (x : Target) (s : List Mark) : Dossier :=
  {x := x, xs := [3,7,8], marks := s}

def partners (v : PartnerPact.Reading) (s : List Mark) (x := base) (t := cut) :=
  evaluate (team x s) (.partnership v) t

theorem internal :
    partners .byContract (signedBy base [vote 7]) = some true ∧
    partners .separate (signedBy base [vote 7]) = some false ∧
    partners .separate (signedBy base [vote 7,vote 8]) = some true ∧
    partners .byContract (signedBy base [vote 8,vote 8]) = some false ∧
    partners .byContract [takeUp base,vote 3,vote 7,vote 8] = some false ∧
    partners .separate [give base,vote 7,vote 8] = some false ∧
    partners .byContract [give base,{takeUp base with person := 7},vote 7] = some false ∧
    partners .byContract [{give base with person := 8},takeUp base,vote 7] = some false ∧
    partners .byContract (signedBy base [vote 7]) base ⟨5,0⟩ = some false ∧
    partners .byContract (signedBy base [vote 7]) base ⟨5,1⟩ = some true ∧
    partners .separate (signedBy base [vote 7,{vote 8 with time := ⟨5,2⟩}]) = some false ∧
    partners .byContract [give base,{takeUp base with time := ⟨5,2⟩},vote 7] = some false ∧
    partners .byContract (signedBy base [{vote 7 with time := ⟨5,0⟩}]) = some true := by
  repeat' first | apply And.intro | rfl

def changedKey : Target :=
  {base with move := {base.move with key := 72}
             right := {base.right with b := {base.right.b with key := 72}}}
def nextMoment := {base with move := {base.move with date := ⟨5,2⟩}}
def twin := {changedKey with paper := 302, move := {changedKey.move with id := 42, date := ⟨5,2⟩}}



theorem twinContracts :
    let old := bargain base (signedBy base [])
    old = bargain twin (signedBy twin []) ∧
    PartnerPact.evaluate (.partnership .byContract) twin.right twin.move cut old
      {group := .partnership [3,7,8],approvals := [(vote 7 twin).approval]} Trials.plain =
      some true ∧
    partners .byContract (signedBy base [vote 7 twin]) twin = some false ∧
    partners .byContract [give twin,takeUp base,vote 7 twin] twin = some false ∧
    partners .byContract [give base,takeUp twin,vote 7 twin] twin = some false ∧
    partners .byContract (signedBy twin [vote 7 twin]) twin = some true ∧
    partners .separate (signedBy twin [vote 7 twin,vote 8]) twin = some false ∧
    partners .separate (signedBy twin [vote 7 twin,vote 8 twin]) twin = some true := by
  repeat' first | apply And.intro | rfl

def reused (x : Target) := partners .byContract [give x,takeUp base,vote 7 x] x
def stale (x : Target) := partners .byContract (signedBy base [vote 7 x])

theorem isolate :
    reused {base with paper := 302} = some false ∧
    reused {base with move := {base.move with id := 42}} = some false ∧
    reused nextMoment = some false ∧
    reused changedKey = some false ∧
    reused {base with amount := 119} = some false ∧
    reused {base with right := {base.right with b := {base.right.b with object := .money 2}}} =
      some false ∧
    partners .byContract (signedBy changedKey [vote 7 changedKey]) changedKey = some true ∧
    partners .byContract (signedBy nextMoment [vote 7 nextMoment]) nextMoment = some true ∧
    stale {base with paper := 302} = some false ∧ stale changedKey = some false ∧
    stale nextMoment = some false ∧
    stale {base with move := {base.move with date := ⟨5,0⟩}} = some false ∧
    stale {base with move := {base.move with deal := 172}} = some false ∧
    stale {base with move := {base.move with id := 42}} = some false ∧
    stale {base with move := {base.move with debtor := 4}} = some false ∧
    stale {base with move := {base.move with old := 4}} = some false ∧
    stale {base with move := {base.move with next := 6}} = some false := by
  repeat' first | apply And.intro | rfl

def roster : List Person := [3,7,9,10]
def elect (s : List Mark) : Dossier :=
  {x := base, xs := roster, marks := signedBy base s}

def pact (q : Quota) : Clause := ⟨base,base.move.date,true,q⟩
def two : Quota := {pool := [7,9,10], minimum := 2}
def agreed := some (pact two)
def gate (s : List Mark) (a := agreed) := evaluate (elect s) (.joint a) cut
def ab := [vote 7,vote 9]
def ac := [vote 7,vote 10]
def bc := [vote 9,vote 10]
def abc := [vote 7,vote 9,vote 10]

theorem pairs :
    gate ab = some true ∧ gate ac = some true ∧ gate bc = some true ∧
    gate abc = some true ∧ gate [] = some false ∧
    gate [vote 7] = some false ∧ gate [vote 9] = some false ∧ gate [vote 10] = some false ∧
    gate [vote 7,vote 7] = some false ∧
    gate [{vote 9 with time := ⟨5,0⟩},vote 9,vote 2,vote 3,vote 8,vote 21] = some false ∧
    gate [vote 7,{vote 9 with time := ⟨5,2⟩}] = some false ∧
    gate [vote 7,vote 9 nextMoment] = some false ∧
    gate [vote 7,vote 9 changedKey] = some false ∧
    gate [vote 7,vote 9 {base with paper := 302}] = some false ∧
    gate ab none = some false ∧ gate abc none = some true := by
  repeat' first | apply And.intro | rfl

def check (s : List Mark) (q : Quota) := gate s (some (pact q))

theorem combined :
    check [] {} = some true ∧ check [] {total := 1} = some false ∧
    check ab {total := 3} = some false ∧ check abc {total := 3} = some true ∧
    check ab {total := 2, required := [7]} = some true ∧
    check bc {total := 2, required := [7]} = some false ∧
    check ab {pool := [9,10], minimum := 2, total := 2, required := [7]} = some false ∧
    check ab {pool := [9,10], minimum := 1, total := 3, required := [7]} = some false ∧
    check abc {pool := [9,10], minimum := 2, total := 3, required := [7]} = some true ∧
    check ab {two with required := [10]} = some false ∧
    check ac {two with required := [10]} = some true ∧
    check [vote 7] {required := [7]} = some true ∧
    check [vote 9] (either [7,9]) = some true ∧
    check [vote 10] (either [7,9]) = some false := by
  repeat' first | apply And.intro | rfl

theorem defects :
    check abc {total := 4} = none ∧ check abc {two with minimum := 4} = none ∧
    check abc (either []) = none ∧ check abc {two with pool := [7,9,9]} = none ∧
    check abc {two with pool := [7,9,11]} = none ∧
    check abc {two with required := [3]} = none ∧
    check abc {two with required := [7,7]} = none ∧
    check abc {two with required := [8]} = none ∧
    evaluate {elect abc with xs := [3,7,9,9,10]} (.joint agreed) cut = none ∧
    evaluate {elect abc with xs := [7,9,10]} (.joint agreed) cut = none ∧
    evaluate {elect abc with xs := [3,7,8,9,10]} (.joint agreed) cut = none ∧
    evaluate {elect abc with xs := [3,2,7,9,10]} (.joint agreed) cut = none ∧
    evaluate {elect abc with xs := [3,7,9,10,10]} (.partnership .separate) cut = none := by
  repeat' first | apply And.intro | rfl

theorem context :
    let debtorRequired : {f : Facts // f.group = .ordinary ∧ f.approvals = []} :=
      ⟨{essential := true},rfl,rfl⟩
    gate ab (some {pact two with since := ⟨5,2⟩}) = some false ∧
    gate abc (some {pact two with since := ⟨5,2⟩}) = some true ∧
    gate ab (some {pact two with effective := false}) = some false ∧
    gate ab (some {pact two with target := changedKey}) = some false ∧
    gate ab (some {pact two with target := {base with paper := 302}}) = some false ∧
    gate ab (some {pact two with target := {base with move := {base.move with deal := 172}}}) =
      some false ∧
    evaluate {elect ab with background := debtorRequired} (.joint agreed) cut = some false ∧
    evaluate {elect (vote 2 :: ab) with background := debtorRequired} (.joint agreed) cut =
      some true ∧
    evaluate {elect (vote 2 changedKey :: ab) with background := debtorRequired}
      (.joint agreed) cut = some false ∧
    evaluate {elect ab with background := ⟨{ban := true},rfl,rfl⟩} (.joint agreed) cut =
      some false ∧
    evaluate (elect ab) (.partnership .byContract) cut = some false ∧
    evaluate (elect abc) (.partnership .separate) cut = some true ∧
    evaluate {elect ab with marks := [give base,takeUp changedKey,vote 7,vote 9]}
      (.joint agreed) cut = some false := by
  repeat' first | apply And.intro | rfl


theorem rest (s : List Mark) : Rest (elect s) cut := by
  refine ⟨rfl,?_,Nat.succ_pos 119,rfl,rfl,rfl,rfl,rfl,rfl,?_,Nat.succ_pos 119,Nat.le_refl 120,
    .inl rfl,.inl rfl,rfl⟩
  · change Matches base.right base.move
    unfold Matches
    decide
  · exact (Votes.permission_iff ..).mpr (.inr ⟨rfl,rfl,.inr rfl⟩)

def yesAt (s : List Mark) (p : Person) :=
  yes base.move p base.move.date (approvals base (signedBy base s))

def voted (s : List Mark) := Witness base (signedBy base s) .vote

private theorem pair_count (v : Person → Bool) :
    tally v [7,9,10] two = true ↔
      (v 7 = true ∧ v 9 = true) ∨ (v 7 = true ∧ v 10 = true) ∨
      (v 9 = true ∧ v 10 = true) := by
  cases a : v 7 <;> cases b : v 9 <;> cases c : v 10 <;>
    simp [tally,two,a,b,c]


theorem two_iff (s) :
    gate s = some true ↔
      (voted s 7 ∧ voted s 9) ∨ (voted s 7 ∧ voted s 10) ∨ (voted s 9 ∧ voted s 10) := by
  have eq : poll (elect s) (.joint agreed) = some (tally (yesAt s) [7,9,10] two) := rfl
  have ok : allowed base.right base.move cut (bargain base (signedBy base s))
      (elect s).facts Trials.plain = true := (PartnerPact.other_iff ..).mpr (rest s)
  unfold gate evaluate
  rw [eq]
  change some (allowed base.right base.move cut (bargain base (signedBy base s))
      (elect s).facts Trials.plain && _) = _ ↔ _
  simp [ok,pair_count,yesAt,voted,PactQuorum.yes_iff]

def oldGate (s : List Mark) (mode : PartnerPact.Policy) (p : Option Pact) :=
  legacy (elect s) cut mode (.joint roster p)

private theorem old_poll (s v p) :
    oldGate s v p = some true ↔
      PartnerPact.poll base.move (approvals base (signedBy base s)) v (.joint roster p) =
        some true := by
  have ok : allowed base.right base.move cut (bargain base (signedBy base s))
      (elect s).facts Trials.plain = true := (PartnerPact.other_iff ..).mpr (rest s)
  change Option.map (fun b => allowed base.right base.move cut (bargain base (signedBy base s))
    (elect s).facts Trials.plain && b)
    (PartnerPact.poll base.move (approvals base (signedBy base s)) v (.joint roster p)) =
    some true ↔ _
  cases PartnerPact.poll base.move (approvals base (signedBy base s)) v (.joint roster p) <;>
    simp [ok]

theorem noTwoOfThree :
    ¬ ∃ mode p, ∀ s, oldGate s mode p = some true ↔ gate s = some true := by
  rintro ⟨mode,p,h⟩
  have law (s) := (old_poll s mode p).symm.trans (h s)
  have bad := old_bound base.move roster mode p
    (approvals base (signedBy base ab)) (approvals base (signedBy base ac))
    (approvals base (signedBy base [vote 7])) (approvals base (signedBy base [vote 9]))
    (by
      intro k
      simp only [vote_iff]
      simp [Witness,signedBy,ab,ac,give,takeUp,vote,base]
      intro first other
      rcases first with e|e
      · exact e
      rcases other with f|f
      · exact f
      exact False.elim ((by decide : (9 : Person) ≠ 10) (e.trans f.symm)))
    (by intro k; simp only [vote_iff]; simp [Witness,signedBy,ab,give,takeUp,vote,base])
    ((law ab).mpr rfl) ((law ac).mpr rfl)
  rcases bad with g|g
  · exact Bool.false_ne_true (Option.some.inj ((law [vote 7]).mp g))
  · exact Bool.false_ne_true (Option.some.inj ((law [vote 9]).mp g))


open Plural.Active (Letter Wire Tape)

def demand (p : Person) : Letter := ⟨81,171,⟨5,3⟩,⟨71,p,2⟩⟩
def wire (p n : Nat) : Wire := ⟨82,171,⟨5,4⟩,⟨71,2,p,.money 1,n⟩⟩
def log (n : Nat) : Tape := ⟨[demand 8],[wire 8 n]⟩
def see (s : List Mark) (p : Person) (q : Tape) (t := cut) (u := Plural.Active.Effect.fixed) :=
  view (elect s) agreed u .all q t p

def Pair (s : List Mark) :=
  (voted s 7 ∧ voted s 9) ∨ (voted s 7 ∧ voted s 10) ∨ (voted s 9 ∧ voted s 10)

theorem moved_iff (s) : Moved (elect s) agreed cut ↔ Pair s := by
  have full : PartnerPact.Full (elect s).x.right (elect s).x.move
      (bargain (elect s).x (elect s).marks) := ⟨rfl,rfl,by change (8 : Person) ≠ 2; decide⟩
  rw [Moved,and_iff_right full,← pass_iff]
  exact two_iff s

theorem people (s p) : Holder (elect s) p ↔ p = 8 ∨ p = 7 ∨ p = 9 ∨ p = 10 := by
  change (p = 8 ∨ p ∈ ([3,7,9,10] : List Person) ∧ p ≠ 3) ↔ _
  simp
  by_cases h : p = 3
  · simp [h]
  simp [h]

theorem presented (s n) (pos : 0 < n) : Presented (elect s) (demand 8) (wire 8 n) cut :=
  ⟨.inl rfl,rfl,rfl,rfl,⟨rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,pos⟩,
    ⟨by change 81 ≠ 41; decide,by change 82 ≠ 41; decide,by change 81 ≠ 82; decide⟩,rfl,rfl,rfl,rfl⟩


theorem account_iff (s p n y) (pos : 0 < n) :
    see s p (log n) = some y ↔ Pair s ∧ (p = 8 ∨ p = 7 ∨ p = 9 ∨ p = 10) ∧
      y = (if 120 ≤ n then .closed else .ready (120 - n) (8 == p) (.only 8)) := by
  rw [see,log,payment_iff _ _ _ _ _ _ _ _ _ (presented s n pos),moved_iff,people]
  rfl

theorem whole :
    transfer (elect ab) agreed cut = some (afterFile (elect ab)) ∧
    (afterFile (elect ab)).debt.file.group.holders.ids = [8,7,9,10] ∧
    (afterFile (elect ab)).debt.file.route 2 8 = {base.right.b with creditor := 8} ∧
    see ab 8 (log 120) ⟨5,1⟩ = some (.deferred 120) ∧
    see ab 8 (log 120) ⟨5,2⟩ = some (.ready 120 false .choice) ∧
    see ab 7 (log 120) ⟨5,2⟩ = some (.ready 120 false .choice) ∧
    see ab 9 (log 120) ⟨5,2⟩ = some (.ready 120 false .choice) ∧
    see ab 10 (log 120) ⟨5,2⟩ = some (.ready 120 false .choice) ∧
    see ab 8 (log 120) ⟨5,3⟩ = some (.ready 120 true (.only 8)) ∧
    see ab 10 (log 120) ⟨5,3⟩ = some (.ready 120 false (.only 8)) ∧
    see ab 8 (log 119) = some (.ready 1 true (.only 8)) ∧
    see ab 10 (log 119) = some (.ready 1 false (.only 8)) ∧
    see ab 8 (log 120) = some .closed ∧ see ab 7 (log 120) = some .closed ∧
    see ab 9 (log 120) = some .closed ∧ see ab 10 (log 120) = some .closed ∧
    see ab 3 (log 120) = none ∧ see [vote 7,vote 7] 10 (log 120) = none ∧
    Plural.Active.evaluate .fixed .all (afterFile (elect ab)) (log 121) cut =
      some ⟨0,[(8,120)],1⟩ := by
  repeat' first | apply And.intro | rfl

def observe (w : Wire) := see ab 10 ⟨[demand 8],[w]⟩

theorem attempts :
    let w := wire 8 120
    observe {w with what := {w.what with forKey := 72}} = some (.ready 120 false (.only 8)) ∧
    observe {w with deal := 172} = some (.ready 120 false (.only 8)) ∧
    observe {w with what := {w.what with giver := 1}} = none ∧
    observe {w with what := {w.what with object := .money 2}} = none ∧
    observe (wire 3 120) = none ∧ observe {w with time := ⟨5,0⟩} = none ∧
    observe {w with time := base.move.date} = none ∧
    observe {w with time := ⟨5,3⟩} = none ∧ observe {w with uid := base.move.id} = none ∧
    see ab 8 ⟨[demand 7],[wire 7 120]⟩ = some .closed ∧
    see ab 7 ⟨[demand 9],[wire 9 120]⟩ = some .closed ∧
    see ab 9 ⟨[demand 10],[wire 10 120]⟩ = some .closed ∧
    see ab 10 ⟨[demand 7],[w]⟩ = some (.ready 120 false (.only 7)) ∧
    see ab 10 ⟨[demand 7],[w]⟩ cut .acceptance = some .closed ∧
    see ab 10 ⟨[demand 8],[wire 8 119,{wire 8 1 with uid := 83,time := ⟨5,5⟩}]⟩ =
      some .closed ∧
    see ab 10 ⟨[demand 8],[wire 8 119,{wire 8 1 with time := ⟨5,5⟩}]⟩ = none := by
  repeat' first | apply And.intro | rfl




def fixed (c : Condition) : Pact := ⟨71,base.move.date,true,c⟩
def alt : PartnerPact.Alternative := ⟨71,base.move.date,true,[7,9]⟩

theorem overlap (s : List Mark) :
    gate s none = oldGate s .original none ∧
    check s {} = oldGate s .original (some (fixed .free)) ∧
    check s {required := [7,9]} = oldGate s .original (some (fixed (.only [7,9]))) ∧
    check s (either [7,9]) = oldGate s (.oneOf alt) none ∧
    check s {required := [7,11]} = oldGate s .original (some (fixed (.only [7,11]))) ∧
    gate s (some {pact two with since := ⟨5,2⟩}) =
      oldGate s (.oneOf {alt with since := ⟨5,2⟩}) none :=
  ⟨fixed_eq (elect s) cut none none rfl,
   fixed_eq (elect s) cut (some (pact {})) (some (fixed .free)) rfl,
   fixed_eq (elect s) cut (some (pact {required := [7,9]})) (some (fixed (.only [7,9]))) rfl,
   oneOf_eq (elect s) cut (some (pact (either [7,9]))) alt rfl,
   fixed_eq (elect s) cut (some (pact {required := [7,11]})) (some (fixed (.only [7,11]))) rfl,
   oneOf_eq (elect s) cut (some {pact two with since := ⟨5,2⟩}) {alt with since := ⟨5,2⟩} rfl⟩



theorem crossed :
    let revise := {base with paper := 302}
    let both := [give base,takeUp revise,vote 7,vote 7 revise]
    let otherDeal := {base with move := {base.move with deal := 172}
                                right := {base.right with b := {base.right.b with deal := 172}}}
    let part := {base with amount := 119}
    let small : Dossier := {x := part, xs := roster, marks := signedBy part [vote 7 part,vote 9 part]}
    let q := some {pact two with target := part}
    partners .byContract both = some false ∧ partners .byContract both revise = some false ∧
    partners .byContract (give revise :: both) revise = some true ∧
    partners .byContract (give revise :: both) = some false ∧
    reused otherDeal = some false ∧
    partners .byContract (signedBy otherDeal [vote 7 otherDeal]) otherDeal = some true ∧
    evaluate {elect [] with marks := [give base,takeUp revise]} (.joint (some (pact {}))) cut =
      some false ∧
    evaluate {elect [] with marks := [give revise,takeUp base]} (.joint (some (pact {}))) cut =
      some false ∧
    evaluate small (.joint q) cut = some true ∧ transfer small q cut = none ∧
    evaluate {small with marks := signedBy base ab} (.joint q) cut = some false ∧
    evaluate small (.joint agreed) cut = some false := by
  repeat' first | apply And.intro | rfl

end Dogma.Cession.Votes.PactQuorum.Tests
