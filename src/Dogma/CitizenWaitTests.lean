import Dogma.CitizenWaitTime



set_option autoImplicit false
namespace Dogma.Verification.CitizenWait.Tests
open Company (Grant Notice relevant)
open Company.Trials Redress.Delay
open Company.Hold (Step)

def due : Moment := ⟨5,1⟩
def before : Moment := ⟨6,0⟩
def replyAt : Moment := ⟨6,1⟩
def after : Moment := ⟨6,2⟩
def calendar : Calendar := ⟨real.bond,due,[],[]⟩
def org : File := ⟨grant,real,false,.document,[],[note .sealed],calendar⟩
def citizen : File :=
  {org with
    g := {grant with firm := false,signatory := 20,posts := [],expires := none}
    p := {real with managerSigned := false}
    personalSigned := true}
def steps : List Step := [.defer,.ask .fromPrincipal,.ask .sealed]


theorem oldGap :
    citizen.p.form = .simple ∧ citizen.personalSigned = true ∧
    citizen.p.managerSigned = false ∧
    special citizen.p before (relevant citizen.g citizen.notices) = true ∧
    Company.Hold.menu citizen.g citizen.p before citizen.notices = [] ∧
    Company.Hold.evaluate citizen.g citizen.p calendar 5 before citizen.notices = none ∧
    Company.Hold.menu org.g org.p before org.notices = steps ∧
    Company.Hold.evaluate org.g org.p calendar 5 before org.notices = some false := by
  repeat' first | apply And.intro | rfl

theorem together :
    answers citizen 5 before = [⟨true,.personal,false,true,false,false,steps,some false⟩] ∧
    answers citizen 5 replyAt = [⟨true,.personal,false,true,true,true,[],some true⟩] ∧
    answers org 5 before = [⟨true,.manager,false,true,false,false,steps,some false⟩] ∧
    answers org 5 replyAt = [⟨true,.manager,false,true,true,true,[],some true⟩] := by
  repeat' first | apply And.intro | rfl

theorem firstSix : First citizen replyAt := by
  simp only [First,show citizen.notices = [note .sealed] from rfl,List.mem_cons,List.not_mem_nil,or_false]
  exact ⟨⟨_,rfl,by unfold Reply Proved; repeat' first | apply And.intro | apply Or.inr | rfl,rfl⟩,
    fun _ e _ => by rw [e]; rfl⟩



theorem whole (n : Nat) (unit : n < 100) (t : Moment) (start : due.through t = true) :
    (Step.defer ∈ menu citizen t ↔ t.earlier replyAt = true) ∧
    evaluate citizen n t = some (replyAt.through t) := by
  have shown : citizen.p.time.through t = true := by
    change (Moment.mk 4 2).through t = true
    simp only [due,Moment.through_iff] at start ⊢
    omega
  have distinct : EventKeys.distinct (keys citizen t) = true := by
    change EventKeys.distinct (35 :: (Company.Hold.visible t [note .sealed]).map
      (fun x => x.entry.uid)) = true
    unfold Company.Hold.visible
    simp only [List.filter]
    split <;> rfl
  have ok : Fits citizen n t := by
    apply (compatible_iff ..).mp
    change (true && decide (n < 100) &&
      (true && true && citizen.p.time.through t && true &&
        EventKeys.distinct (keys citizen t))) = true
    simp [unit,shown,distinct]
  obtain ⟨a,b⟩ := interval citizen n t replyAt firstSix ok rfl rfl rfl (by decide) rfl
  refine ⟨a,?_⟩
  rw [b]
  have base : lateDebt citizen.calendar n t = due.earlier t := by
    change (decide (n < 100) && true && due.earlier t && true) = due.earlier t
    simp [unit]
  rw [base]
  cases e : replyAt.through t
  · simp
  · have past : due.earlier t = true := by
      simp only [due,replyAt,Moment.through_iff,Moment.before_iff] at e ⊢
      omega
    rw [past]; rfl

theorem protectedInterval (t : Moment) (start : due.through t = true)
    (prior : t.earlier replyAt = true) :
    Step.defer ∈ menu citizen t ∧ evaluate citizen 5 t = some false := by
  obtain ⟨a,b⟩ := whole 5 (by decide) t start
  refine ⟨a.mpr prior,?_⟩
  have pre : replyAt.through t = false := by
    rw [←Bool.not_eq_true,Moment.through_iff]
    rw [Moment.before_iff] at prior
    omega
  rw [b,pre]

theorem fromAnswer (t : Moment) (past : replyAt.through t = true) :
    Step.defer ∉ menu citizen t ∧ evaluate citizen 5 t = some true := by
  have start : due.through t = true := by
    simp only [due,replyAt,Moment.through_iff] at past ⊢
    omega
  obtain ⟨a,b⟩ := whole 5 (by decide) t start
  rw [a,b,past]
  simp only [Moment.before_iff,Moment.through_iff] at past ⊢
  exact ⟨by omega,trivial⟩

def newAgent : File :=
  {citizen with
    g := {citizen.g with representative := 98}
    p := {citizen.p with person := 98,named := 98}}

def stranger : File := {citizen with p := {citizen.p with person := 98}}

theorem replacement :
    answers stranger 5 replyAt = [⟨true,.personal,false,false,false,false,[],none⟩] ∧
    answers newAgent 5 replyAt = [⟨true,.personal,false,true,false,false,steps,some false⟩] ∧
    answers {newAgent with notices := [⟨35,response 98 .sealed⟩]} 5 replyAt =
      [⟨true,.personal,false,true,true,true,[],some true⟩] ∧
    menu {newAgent with p := {newAgent.p with agreementNames := [99]}} replyAt = steps ∧
    menu {newAgent with p := {newAgent.p with agreementNames := [98]}} replyAt = [] := by
  repeat' first | apply And.intro | rfl

def mandate : Recipient.Mandate := ⟨99,20,7,3,.period due after⟩
def concurrent := {citizen with laws := [mandate]}
def legal := {concurrent with basis := Basis.statute}
def onlyLaw :=
  {legal with
    p := {legal.p with form := Form.none,authenticSignature := .no}
    personalSigned := false
    notices := []}



theorem grounds :
    answers concurrent 5 before = [⟨true,.personal,true,true,false,false,steps,some false⟩] ∧
    answers legal 5 before = [⟨true,.statute,true,true,false,false,[],some true⟩] ∧
    answers onlyLaw 5 before = [⟨false,.statute,true,false,false,false,[],some true⟩] ∧
    byLaw legal ⟨5,0⟩ = false ∧ byLaw legal due = true ∧ byLaw legal after = false ∧
    evaluate legal 5 after = none ∧
    byLaw {legal with laws := [{mandate with which := 8}]} before = false ∧
    byLaw {newAgent with laws := [mandate]} before = false ∧
    answers {stranger with basis := .statute,laws := [{mandate with who := 98}]} 5 before =
      [⟨true,.statute,true,false,false,false,[],some true⟩] ∧
    byLaw {legal with laws := [{mandate with capacity := .revoked false false true}]} before = false ∧
    answers {citizen with p := {citizen.p with lawException := true}} 5 before =
      [⟨true,.personal,false,true,false,false,[],some true⟩] := by
  repeat' first | apply And.intro | rfl

def unsigned :=
  {citizen with personalSigned := false,p := {citizen.p with authenticSignature := .unknown}}
def stricter := {citizen with g := {citizen.g with specialForm := true}}
def alleged := {citizen with p := {citizen.p with authenticSignature := .unknown}}
def falsePaper := {citizen with p := {citizen.p with authenticSignature := .no}}

theorem formCases :
    menu unsigned before = [] ∧ menu {unsigned with p := real} before = [] ∧
    menu {citizen with g := {citizen.g with signatory := 12}} before = [] ∧
    menu {org with personalSigned := true,p := citizen.p} before = [] ∧
    requirement stricter = .further ∧ menu stricter before = [] ∧ evaluate stricter 5 before = none ∧
    menu {citizen with p := {citizen.p with form := .notarial}} before = [] ∧
    menu {citizen with p := {citizen.p with form := .none}} before = [] ∧
    menu {citizen with p := {citizen.p with identified := false}} before = [] ∧
    menu {citizen with p := {citizen.p with handedByPrincipal := true}} before = [] ∧
    menu {citizen with g := {citizen.g with forReceipt := false}} before = [] ∧
    menu {citizen with g := {citizen.g with debt := {grant.debt with source := 11}}} before = [] ∧
    menu {citizen with g := {citizen.g with signed := due}} before = [] ∧
    menu citizen ⟨4,1⟩ = [] := by
  repeat' first | apply And.intro | rfl

theorem signatureCases :
    byDocument citizen before = .yes ∧ byDocument falsePaper before = .no ∧
    answers falsePaper 5 before = [⟨false,.personal,false,false,false,false,steps,some false⟩] ∧
    answers falsePaper 5 after = [⟨false,.personal,false,false,true,true,[],some true⟩] ∧
    byDocument alleged before = .unknown ∧
    answers alleged 5 before =
      [⟨false,.personal,false,false,false,false,steps,some false⟩,
       ⟨true,.personal,false,true,false,false,steps,some false⟩] ∧
    answers {citizen with p := {citizen.p with authenticSignature := .conflict}} 5 before = [] ∧
    answers {org with g := {grant with signatory := 13}} 5 before =
      [⟨true,.manager,false,false,false,false,steps,some false⟩] ∧
    byDocument {org with g := {grant with signatory := 13,signed := ⟨3,0⟩}} before = .yes := by
  repeat' first | apply And.intro | rfl

def withReply (x : Item Confirmation) := {citizen with notices := [⟨35,x⟩]}
def good := response 99 .fromPrincipal
def tooEarly := {good with time := ⟨1,9⟩}
def laterWrong : Notice := ⟨35,{response 98 .sealed with uid := 43,time := after}⟩

theorem communications :
    menu (withReply good) replyAt = [] ∧ menu (withReply good) before = steps ∧
    menu (withReply (response 99 .selfReport)) replyAt = steps ∧
    menu {citizen with notices := [{note .sealed with document := 36}]} replyAt = steps ∧
    menu (withReply {good with deal := 4}) replyAt = steps ∧
    menu (withReply {good with what := {good.what with byWhom := 99}}) replyAt = steps ∧
    menu (withReply {good with what := {good.what with addressedTo := 11}}) replyAt = steps ∧
    menu (withReply {good with what := {good.what with forKey := 8}}) replyAt = steps ∧
    verified citizen.p replyAt tooEarly = true ∧ received (withReply tooEarly) replyAt = false ∧
    menu (withReply tooEarly) replyAt = steps ∧
    menu (withReply {good with time := grant.signed}) due = [] ∧
    answers {citizen with notices := [note .sealed,laterWrong]} 5 after =
      answers citizen 5 after ∧
    evaluate {citizen with notices := [laterWrong,note .sealed]} 5 after = some true := by
  repeat' first | apply And.intro | rfl

def ended (visible : Bool) :=
  {citizen with g := {citizen.g with expires := some replyAt,endVisible := visible}}



theorem expiredReply :
    answers (ended true) 5 replyAt = [⟨true,.personal,false,false,true,false,[],none⟩] ∧
    answers (ended false) 5 replyAt = [⟨true,.personal,false,false,true,false,[],some true⟩] ∧
    answers {ended false with notices := []} 5 after =
      [⟨true,.personal,false,false,false,false,steps,some false⟩] ∧
    withinTerm {ended true with notices := [numbered 42]} after = true ∧
    byDocument {ended true with notices := [numbered 42]} after = .no ∧
    received citizen due = false ∧ received citizen replyAt = true ∧
    withinTerm citizen replyAt = true ∧
    due.earlier replyAt = true := by
  repeat' first | apply And.intro | rfl

def unready := {citizen with p := {citizen.p with ready := false}}
def extended := {citizen with calendar := {calendar with due := replyAt}}
def closedPart := {citizen with calendar := {calendar with stops := [(⟨0,6⟩,replyAt)]}}
def block : Span := ⟨real.bond,⟨5,6⟩,replyAt,after,true,false⟩
def obstacle := {citizen with calendar := {calendar with barriers := [block]}}
def repeated := {citizen with notices := [note .sealed,note .sealed]}

theorem edges :
    evaluate citizen 5 due = some false ∧ lateDebt calendar 5 due = false ∧
    lateDebt calendar 5 ⟨5,2⟩ = true ∧ evaluate citizen 5 ⟨5,2⟩ = some false ∧
    menu unready before = steps ∧ evaluate unready 5 before = some true ∧
    evaluate extended 5 replyAt = some false ∧ evaluate extended 5 after = some true ∧
    evaluate closedPart 5 replyAt = some false ∧ evaluate closedPart 6 replyAt = some true ∧
    evaluate obstacle 5 replyAt = some false ∧ evaluate obstacle 5 after = some true ∧
    evaluate repeated 5 before = some false ∧ evaluate repeated 5 replyAt = none ∧
    evaluate {citizen with notices := [numbered 35]} 5 before = none ∧
    evaluate citizen 100 replyAt = none ∧ evaluate stranger 5 replyAt = none ∧
    evaluate {citizen with calendar := {calendar with debt := {real.bond with source := 9}}}
      5 before = none := by
  repeat' first | apply And.intro | rfl

def planned := {paid with time := before}

theorem noObligation :
    Step.defer ∈ menu citizen before ∧
     Request.Choice.omit ∈ Request.choices citizen.p.bond planned {} ∧
     Request.Choice.demand (Request.form citizen.p.bond 99) ∈ Request.choices citizen.p.bond planned {} ∧
     DutyToShow {} false = false ∧ DutyToShow {} true = true := by
  have right : Step.defer ∈ menu citizen before := by decide
  exact ⟨right,optional citizen before planned right rfl (by
    apply (direct_iff ..).mp
    rfl)⟩


theorem counter :
    (¬ ∀ f : File, special f.p before (relevant f.g f.notices) = true →
        Step.defer ∈ menu f before) ∧
    (¬ ∀ f : File, Step.defer ∈ menu f before → byDocument f before = .yes) ∧
    (¬ ∀ f : File, Step.defer ∈ menu f before → evaluate f 5 before = some false) ∧
    (¬ ∀ f : File, evaluate f 5 replyAt = some false → Step.defer ∈ menu f replyAt) ∧
    (¬ ∀ f : File, menu f before = [] → received f before = true) ∧
    (¬ ∀ f : File, received f replyAt = true → withinTerm f replyAt = true) := by
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩
  · exact (show Step.defer ∉ menu unsigned before by decide) (h unsigned rfl)
  · exact (show byDocument falsePaper before ≠ .yes by decide) (h falsePaper (by decide))
  · exact (show evaluate unready 5 before ≠ some false by decide) (h unready (by decide))
  · exact (show Step.defer ∉ menu closedPart replyAt by decide) (h closedPart rfl)
  · exact (show received stricter before ≠ true by decide) (h stricter rfl)
  · exact (show withinTerm (ended true) replyAt ≠ true by decide) (h (ended true) rfl)

end Dogma.Verification.CitizenWait.Tests
