import Dogma.UnderlyingGroundReview
import Dogma.Quality
import Dogma.MainProtectionTests

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

namespace Dogma.Backing.UnderlyingGround.Tests
open Main (entry view collateral)
open Return.Mortgage (Form)


def job : Bond := ⟨41,51,61,.agreement,2,1,.doAct,.work 4,1⟩
def due : Moment := ⟨7,1⟩
def file (b : Bond) (ev : Evidence) (es : List (Item Delivery) := []) : Main.File :=
  ⟨b,⟨1,0⟩,due,due,es,ev⟩
def item (target k : Nat) : Item Delivery := ⟨88,51,due,⟨41,2,target,.work k,1⟩⟩
def form (b : Bond) (cert : Bool) : Form := ⟨b,true,true,cert,13⟩
def security (b : Bond) (cert : Bool) := collateral (form b cert) 3

def underLaw := {job with basis := .statute}
theorem b972Ground :
    entry (file underLaw .yes) (security underLaw false) = some false ∧
    (view (file underLaw .yes)).demand = some underLaw ∧
    Main.inspect (file underLaw .yes) (security underLaw false) = [] ∧
    Main.inspect (file underLaw .yes) (security underLaw true) = [] := by
  repeat' first | apply And.intro | rfl


def rule : Rule := ⟨90,.quote,.code,8,.work 4,1⟩
def event : Item Incident := ⟨61,51,⟨1,0⟩,⟨90,8,41,2,1,1⟩⟩
def law : Dossier := {file := file underLaw .yes, cause := .statute rule (some event)}
def bad := security underLaw false
def good := security underLaw true
def early := {law with file := {law.file with cut := ⟨7,0⟩}}

def report (d : Dossier) (y : Main.Protection) :=
  (inspect d y).map fun (p,a) => (p.preliminary.isSome,p.request .outstanding,
    p.request .present,p.request .perform,a)

def yes (b : Bond) (a : Option Bool := some false) :=
  (true,some b,some b,some b,a)



theorem changedCut :
    entry early.file bad = some false ∧ (view early.file).demand = none ∧
    Main.inspect early.file bad = [] ∧
    report early bad = [(true,some underLaw,none,none,some false)] ∧
    report law bad = [yes underLaw] ∧ report law good = [yes underLaw (some true)] ∧
    report law (collateral {form underLaw false with required := false} 3) =
      [yes underLaw (some true)] ∧
    report law (security {underLaw with source := 62} false) = [yes underLaw none] ∧
    report law (security job false) = [yes underLaw none] := by
  repeat' first | apply And.intro | rfl

def checkFact (d : Dossier) :=
  (inspect d (security d.file.bond false)).map fun (p,a) =>
    (p.complete,p.sound,p.request .present,a)

def fact (c : Cause) := checkFact {law with cause := c}
def absent := (false,true,(none : Option Bond),some false)

theorem notFromLawAlone :
    fact (.statute rule none) = [absent] ∧
    fact (.statute rule (some {event with deal := 52})) = [absent] ∧
    fact (.statute rule (some {event with time := ⟨1,1⟩})) = [absent] ∧
    fact (.statute rule (some {event with what := {event.what with creditor := 9}})) = [absent] ∧
    fact (.statute {rule with law := 91} (some event)) = [absent] ∧
    fact (.statute {rule with trigger := 9} (some event)) = [absent] ∧
    fact (.statute {rule with reference := .none} (some event)) = [absent] ∧
    fact (.statute {rule with reference := .otherLaw} (some event)) = [absent] ∧
    fact (.statute {rule with reading := .explanation, reference := .otherLaw} (some event)) =
      [(true,true,some underLaw,some false)] := by
  repeat' first | apply And.intro | rfl

def creation : Act := ⟨61,⟨.municipality,12,13⟩,true,⟨0,2⟩⟩
def ordered := {job with basis := .derived 61}
def publicFile (a : Act) : Dossier :=
  {file := file ordered .yes, cause := .act rule a (some event)}

def meeting : Origin.Assembly := ⟨2,1,[],61,[⟨2,61⟩,⟨1,61⟩]⟩
def deed (m : Origin.Assembly) : Item DealTerms :=
  ⟨61,51,⟨1,0⟩,⟨41,⟨1,2,.doAct,.work 4,1⟩,⟨.bilateral m,false,false,0⟩⟩⟩
def agreement (m : Origin.Assembly) : Dossier :=
  {file := file job .yes, cause := .transaction (deed m)}

theorem actAndContract :
    report (publicFile creation) (security ordered false) = [yes ordered] ∧
    checkFact (publicFile {creation with number := 62}) = [absent] ∧
    checkFact (publicFile {creation with issued := ⟨1,1⟩}) = [absent] ∧
    checkFact (publicFile {creation with empowered := false}) = [absent] ∧
    checkFact (publicFile {creation with issuer := ⟨.privateActor,12,13⟩}) = [absent] ∧
    fact (.act rule creation (some event)) = [absent] ∧
    report (agreement meeting) (security job false) = [yes job] ∧
    report (agreement meeting) (security job true) = [yes job (some true)] ∧
    checkFact (agreement {meeting with votes := [⟨2,61⟩,⟨1,60⟩]}) = [absent] ∧
    fact (.transaction (deed meeting)) = [absent] := by
  repeat' first | apply And.intro | rfl


def cost : Bond := ⟨2,7,2,.statute,20,10,.doAct,.money 1,8⟩
def fee : Bond := ⟨1,7,1,.unilateral,20,10,.doAct,.money 1,30⟩
def care (h : Rescue.File) : Dossier :=
  {file := {file cost .yes with start := ⟨6,1⟩}, cause := .expenses {h with cutoff := ⟨6,1⟩}}
def promise (h : Rescue.File) : Dossier :=
  {file := {file fee .yes with start := ⟨3,1⟩}, cause := .reward {h with cutoff := ⟨3,1⟩}}

theorem rescue :
    report (care (Rescue.common 10)) (security cost false) = [yes cost] ∧
    report (promise (Rescue.common 10)) (security fee false) = [yes fee] ∧
    checkFact (care {Rescue.common 10 with back := none}) = [absent] ∧
    checkFact (care {Rescue.common 10 with back := some ⟨2,21,⟨6,1⟩⟩}) = [absent] ∧
    checkFact (promise {Rescue.common 10 with discovered := none}) = [absent] ∧
    report (care {Rescue.common 10 with announced := none}) (security cost false) =
      [yes cost] := by
  repeat' first | apply And.intro | rfl

def window : Window := ⟨71,underLaw,⟨7,0⟩,due⟩
def stay := {law with restrictions := {objection := some window}}
def stopped := {law with restrictions := {interruption := some window}}
def later := {law.file with cut := ⟨7,2⟩}

theorem threeStages :
    report stay bad = [(true,some underLaw,none,none,some false)] ∧
    report stopped bad = [(true,some underLaw,some underLaw,none,some false)] ∧
    report {stopped with file := later} bad = [yes underLaw] ∧
    report {stay with file := later} bad = [yes underLaw] ∧
    report {law with restrictions := {objection := some {window with target := job}}} bad =
      [yes underLaw] := by
  repeat' first | apply And.intro | rfl

def block : Edict.Order :=
  ⟨77,⟨.state,12,13⟩,underLaw,⟨0,1⟩,⟨6,0⟩,due,true,9,4,true⟩
def way : Edict.Way := ⟨⟨41,51,1,2,.work 4,true,true,10⟩,9,4,true⟩
def misconduct : Edict.Trigger := ⟨.omission,2,77,⟨5,1⟩,true,true⟩
def ban : Ban := ⟨block,[way],true,[misconduct]⟩
def barred (a : Ban) := {law with restrictions := {ban := some a}}

theorem publicBan :
    report (barred ban) bad = [(true,some underLaw,none,none,some false)] ∧
    report (barred {ban with causes := [{misconduct with wrongful := false}]}) bad =
      [(true,none,none,none,some false)] ∧
    report (barred {ban with paths := [way,{way with area := 10}]}) bad = [yes underLaw] ∧
    report (barred {ban with order := {block with starts := ⟨7,2⟩}}) bad = [yes underLaw] ∧
    inspect (barred {ban with complete := false}) bad = [] ∧
    inspect {barred ban with file := file underLaw .yes [item 1 4]} bad = [] := by
  repeat' first | apply And.intro | rfl

def pieces (m : Nat) := {underLaw with units := m}
def delivery (m : Nat) : Item Delivery := ⟨88,51,due,⟨41,2,1,.work 4,m⟩⟩
def contested (e : Evidence) (paid : Nat) : Dossier :=
  {file := file (pieces 5) .yes [delivery paid]
   cause := .statute rule (some {event with what := {event.what with count := 5}})
   scope := .disputed 70 2 e}
def accounts (d : Dossier) (cert : Bool) :=
  (inspect d (security (pieces 5) cert)).map fun (p,a) =>
    (p.assessed,p.preliminary.map Main.Content.ledger,p.request .present,a)



theorem work :
    accounts (contested .unknown 1) false =
      [(3,some ⟨1,2,0⟩,some (pieces 2),some false),(5,some ⟨1,4,0⟩,some (pieces 4),some false)] ∧
    accounts (contested .unknown 1) true =
      [(3,some ⟨1,2,0⟩,some (pieces 2),some true),(5,some ⟨1,4,0⟩,some (pieces 4),some true)] ∧
    accounts (contested .unknown 3) false =
      [(3,some ⟨3,0,0⟩,none,some false),(5,some ⟨3,2,0⟩,some (pieces 2),some false)] ∧
    accounts (contested .unknown 4) false =
      [(3,some ⟨3,0,1⟩,none,some false),(5,some ⟨4,1,0⟩,some (pieces 1),some false)] ∧
    accounts (contested .no 1) false = [(3,some ⟨1,2,0⟩,some (pieces 2),some false)] ∧
    accounts (contested .yes 1) false = [(5,some ⟨1,4,0⟩,some (pieces 4),some false)] ∧
    accounts (contested .conflict 1) false = [] ∧
    accounts {contested .unknown 1 with scope := .disputed 70 6 .unknown} false = [] ∧
    accounts {contested .unknown 1 with scope := .disputed 70 5 .unknown} false =
      [(0,some ⟨0,0,1⟩,none,some false),(5,some ⟨1,4,0⟩,some (pieces 4),some false)] := by
  repeat' first | apply And.intro | rfl

def deliveries (es : List (Item Delivery)) :=
  report {law with file := file underLaw .yes es} bad

theorem credited :
    deliveries [item 1 4] = [(true,none,none,none,some false)] ∧
    deliveries [item 1 5] = [yes underLaw] ∧
    deliveries [item 9 4] = [yes underLaw] ∧
    deliveries [{item 1 4 with deal := 52}] = [yes underLaw] ∧
    deliveries [{item 1 4 with time := ⟨7,2⟩}] = [yes underLaw] ∧
    deliveries [{item 1 4 with time := ⟨0,2⟩}] = [] ∧
    deliveries [item 1 4,item 1 4] = [] := by
  repeat' first | apply And.intro | rfl

def evidence (d : Dossier) (ev : Evidence) := {d with file := {d.file with binding := ev}}

theorem lowerBounds :
    let y := security (pieces 5) false
    let d := contested .unknown 1
    atLeast d y .present 2 = .yes ∧ atLeast d y .present 3 = .unknown ∧
    atLeast d y .present 4 = .unknown ∧ atLeast d y .present 5 = .no ∧
    atLeast (evidence d .unknown) y .present 2 = .unknown ∧
    atLeast (evidence d .conflict) y .present 2 = .conflict ∧
    atLeast (contested .conflict 1) y .present 2 = .conflict ∧
    atLeast (contested .unknown 3) y .present 1 = .unknown ∧
    atLeast (contested .unknown 5) y .outstanding 1 = .no := by
  repeat' first | apply And.intro | rfl

theorem fork :
    reliability law bad = .yes ∧ reliability (evidence law .no) bad = .no ∧
    reliability (evidence law .unknown) bad = .unknown ∧
    checkFact (evidence law .unknown) =
      [(true,false,none,some false),(true,true,some underLaw,some false)] ∧
    checkFact (evidence law .no) = [(true,false,none,some false)] ∧
    checkFact (evidence law .conflict) = [] ∧
    report (evidence (publicFile creation) .no) (security ordered true) =
      [(false,none,none,none,some true)] ∧
    report (evidence (agreement meeting) .no) (security job true) =
      [(false,none,none,none,some true)] ∧
    report (evidence (agreement meeting) .no) (security job false) =
      [(false,none,none,none,some false)] := by
  repeat' first | apply And.intro | rfl



theorem neither :
    (¬ ∀ (d : Dossier) (y : Main.Protection) (p : Primary),
        (p,some false) ∈ inspect d y → p.complete = true → p.sound = false) ∧
    (¬ ∀ (d : Dossier) (y : Main.Protection) (p : Primary) (a : Bool),
        (p,some a) ∈ inspect d y → p.complete = true → p.sound = false → a = false) := by
  constructor
  · intro h
    have no : true = false := h law bad (assess law true 1) (List.mem_cons_self ..) rfl
    contradiction
  · intro h
    have no : true = false := h (evidence law .no) good (assess (evidence law .no) false 1)
      true (List.mem_cons_self ..) rfl rfl
    contradiction



theorem onlyWork (b : Bond) :
    (∃ p, (p,some false) ∈ inspect (contested .unknown 1) (security (pieces 5) false) ∧
      p.request .present = some b) ↔ b = pieces 2 ∨ b = pieces 4 := by
  let d := contested .unknown 1
  have rows : inspect d (security (pieces 5) false) =
      [(assess d true 3,some false),(assess d true 5,some false)] := rfl
  have two : (assess d true 3).request .present = some (pieces 2) := rfl
  have four : (assess d true 5).request .present = some (pieces 4) := rfl
  rw [rows]
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,and_true]
  constructor
  · rintro ⟨p,h,q⟩
    rcases h with rfl|rfl
    · exact .inl (Option.some.inj (q.symm.trans two))
    · exact .inr (Option.some.inj (q.symm.trans four))
  · rintro (rfl|rfl)
    · exact ⟨_,.inl rfl,two⟩
    · exact ⟨_,.inr rfl,four⟩




def site (place : Nat) : Quality.Event := ⟨item 1 4,place,true⟩
def order : Quality.Order := ⟨underLaw,due,[⟨.term,7⟩]⟩
def confirmed (o : Quality.Order) (e : Quality.Event) :=
  if (Quality.inspect .alternative o e).finished then [e.act] else []

theorem confirmed_iff (o e x) : x ∈ confirmed o e ↔
    Quality.Exact .alternative o e ∧ e.received = true ∧ x = e.act := by
  unfold confirmed
  split
  · next h =>
    obtain ⟨q,r⟩ := (Quality.complete_iff ..).mp h
    simp [q,r]
  · next h =>
    exact ⟨fun m => False.elim (List.not_mem_nil _ m),
      fun a => False.elim (h ((Quality.complete_iff ..).mpr ⟨a.1,a.2.1⟩))⟩

theorem siteAttack :
    deliveries [(site 8).act] = deliveries [(site 7).act] ∧
    deliveries [(site 8).act] = [(true,none,none,none,some false)] ∧
    deliveries (confirmed order (site 7)) = [(true,none,none,none,some false)] ∧
    deliveries (confirmed order (site 8)) = [yes underLaw] ∧
    deliveries (confirmed order {site 7 with received := false}) = [yes underLaw] := by
  repeat' first | apply And.intro | rfl

end Dogma.Backing.UnderlyingGround.Tests
