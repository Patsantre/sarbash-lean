import Dogma.DistinctDebts


set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
namespace Dogma.Destination

def credited (zs : List Share) (i : Key) :=
  spent (zs.filter fun z => z.entry.bond.key == i)

theorem accurate {zs : List Share} (h : Unique (zs.map Share.entry)) (s : Share) (u : s ∈ zs) :
    credited zs s.entry.bond.key = s.received := by
  induction zs with
  | nil => cases u
  | cons a as ih =>
    cases h with
    | add other tail =>
      rcases List.mem_cons.mp u with rfl|w
      · have g : as.filter (fun z => z.entry.bond.key == s.entry.bond.key) = [] := by
          rw [List.filter_eq_nil]
          intro z m k
          exact other _ (List.mem_map.mpr ⟨z,m,rfl⟩) ((beq_iff_eq _ _).mp k).symm
        simp [credited,List.filter,g,spent]
      · have g := other _ (List.mem_map.mpr ⟨s,w,rfl⟩)
        have no : (a.entry.bond.key == s.entry.bond.key) = false :=
          Bool.eq_false_iff.mpr (fun k => g ((beq_iff_eq _ _).mp k))
        simpa [credited,List.filter,no] using ih tail w

def debt (k n born : Nat) (due : Option Nat) (secured := false) (o := Object.money 1) : Entry :=
  ⟨⟨k,k,k,.agreement,2,1,.doAct,o,n⟩,born,due,secured⟩

def paid (n : Nat) (o := Object.money 1) : Payment := ⟨22,⟨40,4⟩,2,1,o,n⟩
def note (k : Key) : Message :=
  {payment:=22,byWhom:=2,toWhom:=1,forKey:=k,mode:=.document,sent:=⟨40,4⟩}
def named (k : Key) := Signal.only (note k)
def amounts (r : Result) :=
  (credited r.rows 7,credited r.rows 8,credited r.rows 9,r.held,r.unresolved)
def firstDebt := debt 7 100 1 (some 5)
def secondDebt := debt 8 100 2 (some 8)
def earlyB := debt 8 100 2 (some 3)
def pair := [firstDebt,secondDebt]
def together := [firstDebt,{secondDebt with due:=some 5}]
def mixed := [{firstDebt with secured:=true},secondDebt]
def protectedPair := mixed.map fun e => {e with secured:=true}
def coal : List Entry :=
  [debt 7 10 1 (some 5) false (.thing 80),debt 8 10 2 (some 8) false (.thing 80)]

theorem mine :
    amounts (report {} (paid 10 (.thing 80)) coal (named 8) usual) = (0,10,0,0,none) ∧
    amounts (report {} (paid 10 (.thing 80)) coal (named 7) usual) = (10,0,0,0,none) ∧
    amounts (report {} (paid 10 (.thing 80)) coal .absent usual) = (10,0,0,0,none) ∧
    amounts (report {} (paid 10 (.thing 80)) coal .unknown usual) =
      (0,0,0,10,some .missingDirection) ∧
    (report {} (paid 10) coal (named 8) usual).unresolved = some .accounts ∧
    (report {} (paid 10) [firstDebt,firstDebt] (named 7) usual).unresolved = some .accounts ∧
    (report {} {paid 10 with payer:=9} pair (named 7) usual).unresolved = some .accounts ∧
    (report {} {paid 10 with payee:=9} pair (named 7) usual).unresolved = some .accounts ∧
    (report {} (paid 10) [{firstDebt with born:=42},secondDebt] (named 8) usual).unresolved =
      some .accounts := by
  repeat' first | apply And.intro | rfl

def observe (m : Message) (v : View := explanation) :=
  amounts (report {view:=v} (paid 100) pair (.only m) usual)

def toB := (0,100,0,0,(none : Option Problem))
def toA := (100,0,0,0,(none : Option Problem))

theorem utterance :
    observe (note 8) = toB ∧
    observe {note 8 with mode:=.oral} = toB ∧
    observe {note 8 with mode:=.conduct} = toB ∧
    observe {note 8 with mode:=.unexpressed} = toA ∧
    observe {note 8 with toWhom:=9} = toA ∧
    observe {note 8 with byWhom:=1} = toA ∧
    observe {note 8 with byWhom:=4} = toA ∧
    observe {note 8 with payment:=23} = toA ∧
    observe {note 8 with forKey:=9} = toA ∧
    observe {note 8 with heard:=.no} = toA ∧
    observe {note 8 with heard:=.no} quotation = toB ∧
    observe {note 8 with heard:=.unknown} = (0,0,0,100,some .missingDirection) ∧
    observe {note 8 with heard:=.conflict} = (0,0,0,100,some .contradiction) ∧
    observe {note 8 with followed:=.no} = toB ∧
    observe {note 8 with followed:=.no} strong = toA ∧
    violation (paid 100) pair {note 8 with followed:=.no} ⟨true,true,true,false⟩ = true := by
  repeat' first | apply And.intro | rfl

def month (v : View) := amounts (report {view:=v} (paid 100) [firstDebt,earlyB]
  (.only {note 7 with sent:=⟨10,4⟩}) usual)

theorem timing :
    month explanation = toA ∧ month quotation = toB ∧
    observe {note 8 with sent:=⟨40,3⟩} quotation = toA ∧
    observe {note 8 with sent:=⟨40,3⟩} explanation = toB ∧
    observe {note 8 with sent:=⟨40,3⟩,persisted:=.no} explanation = toA ∧
    observe {note 8 with sent:=⟨40,4⟩,prompt:=.no} quotation = toB ∧
    observe {note 8 with sent:=⟨40,5⟩} quotation = toB ∧
    observe {note 8 with sent:=⟨40,5⟩,prompt:=.no} quotation = toA ∧
    observe {note 8 with sent:=⟨40,5⟩,prompt:=.unknown} quotation =
      (0,0,0,100,some .missingDirection) := by
  repeat' first | apply And.intro | rfl

def best (es : List Entry) (r : Rule := {}) (d := usual) (n := 100) :=
  report r (paid n) es .absent d

theorem protection :
    amounts (best mixed) = toB ∧ (best mixed).reasons = [.unsecured] ∧
    amounts (best mixed {path:=.timeOnly}) = toA ∧
    amounts (best protectedPair) = toA ∧
    (best protectedPair {path:=.securityOnly}).unresolved = some .allSecured ∧
    (best pair {path:=.securityOnly}).unresolved = some .noSecurityPriority ∧
    (best mixed {} ⟨⟨.yes,.no⟩,plain⟩).unresolved = some .law ∧
    (best mixed {} ⟨⟨.no,.yes⟩,plain⟩).unresolved = some .agreement ∧
    (best pair {} ⟨plain,⟨.yes,.no⟩⟩).unresolved = some .law ∧
    (best pair {} ⟨plain,⟨.no,.yes⟩⟩).unresolved = some .agreement ∧
    (best pair {} ⟨plain,⟨.no,.unknown⟩⟩).unresolved = some .needExceptionFacts ∧
    amounts (report {} (paid 100) mixed (named 7) ⟨⟨.yes,.no⟩,plain⟩) = toA ∧
    amounts (best [secondDebt,firstDebt]) = toA ∧
    amounts (best [debt 7 100 1 (some 55),debt 8 100 2 (some 54)]) = toB := by
  repeat' first | apply And.intro | rfl

def tiedBirth := [debt 7 100 1 none,debt 8 200 1 none]
def unlike := [firstDebt,debt 8 100 2 none]
def later := debt 9 100 1 (some 12)
def partialGroup := together ++ [later]
def extended : Rule := {subgroup:=true,recycle:=true}

theorem timeTies :
    amounts (report {} (paid 100) together (named 7) usual) = toA ∧
    amounts (report {isolatedTie:=true} (paid 100) together (named 7) usual) =
      (50,50,0,0,none) ∧
    amounts (best [{firstDebt with secured:=true},debt 8 100 2 (some 5)]) = toB ∧
    amounts (best together) = (50,50,0,0,none) ∧
    (best unlike).unresolved = some .differentClocks ∧
    amounts (best unlike {calendar:=true}) = toB ∧
    (best [firstDebt,debt 8 100 5 none]).unresolved = some .differentClocks ∧
    amounts (best [debt 7 100 4 none,debt 8 100 2 none]) = toB ∧
    amounts (best tiedBirth {} usual 90) = (30,60,0,0,none) ∧
    (best tiedBirth {birthTie:=false} usual 90).unresolved = some .equalWithoutTerm ∧
    (best [debt 7 100 1 (some 45),debt 8 100 2 (some 45)]
       {futureTie:=false}).unresolved = some .datesNotDue ∧
    (best partialGroup).unresolved = some .partialTie ∧
    amounts (best partialGroup extended) = (50,50,0,0,none) ∧
    amounts (best partialGroup {subgroup:=true} usual 240) = (100,100,0,40,some .carry) ∧
    amounts (best partialGroup extended usual 240) = (100,100,40,0,none) ∧
    amounts (report extended (paid 170) pair (named 8) usual) = (70,100,0,0,none) ∧
    amounts (best together {} usual 99) = (0,0,0,99,some .fraction) := by
  repeat' first | apply And.intro | rfl

theorem conflicts :
    let result := fun r s d => amounts (report r (paid 100) together s d)
    let tied := {extended with isolatedTie:=true}
    let blocked := (0,0,0,100,some Problem.contradiction)
    result tied (.only {note 8 with heard:=.conflict}) usual=blocked ∧
    result tied .contradictory usual=blocked ∧
    result {} (named 7) {usual with second:={plain with contract:=.conflict}}=blocked ∧
    result tied (named 7) {usual with second:={plain with statute:=.conflict}}=blocked ∧
    result {} (named 7) {usual with third:={plain with statute:=.conflict}}=blocked ∧
    result tied (.only {note 8 with heard:=.unknown}) usual=(50,50,0,0,none) ∧
    result {} (named 7) {usual with third:={plain with statute:=.unknown}}=toA := by
  repeat' first | apply And.intro | rfl

theorem noHistory (r p a es s d) (bad : ¬Histories s d) :
    report r p (a::es) s d=⟨[],[],some .contradiction,p.units⟩ := by
  simp [report,select,consistent_iff,bad,run,settle]

end Dogma.Destination
