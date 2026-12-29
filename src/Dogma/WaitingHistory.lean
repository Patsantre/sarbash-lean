import Dogma.WaitingHistoryRule




set_option autoImplicit false
namespace Dogma.WaitingHistory
open Verification Verification.CitizenWait Verification.CitizenWait.Share
open Verification.CitizenWait.Share.Ranges Verification.CitizenWait.Share.Ranges.Presented
open Company.Hold (Step)
open Redress.Delay (openAt lateDebt)

def cash : Object → Bool
  | .money _ => true
  | _ => false

def thing : Object → Bool
  | .thing _ => true
  | _ => false

def whole : Reading → Bool
  | .whole => true
  | _ => false


def shape (h : Book) (n : Nat) (t : Moment) :=
  let xs := seen h.receipts t
  let b := h.file.p.bond
  (h.paper.divisible == .yes &&
    (decide (xs.length ≤ 1) || (xs.length == 2 && cash b.object))) ||
  (h.paper.divisible == .no && whole h.reading && thing b.object &&
    b.conduct == .doAct && b.units == 1 && n == 0 &&
    decide (xs.length ≤ 1) && xs.all (fun x => x.what.units == 1))

def Shape (h : Book) (n : Nat) (t : Moment) :=
  let xs := seen h.receipts t
  let b := h.file.p.bond
  (h.paper.divisible = .yes ∧
    (xs.length ≤ 1 ∨ (xs.length = 2 ∧ ∃ k, b.object = .money k))) ∨
  (h.paper.divisible = .no ∧ h.reading = .whole ∧ (∃ k, b.object = .thing k) ∧
    b.conduct = .doAct ∧ b.units = 1 ∧ n = 0 ∧
    xs.length ≤ 1 ∧ ∀ x ∈ xs, x.what.units = 1)

theorem shape_iff (h n t) : shape h n t = true ↔ Shape h n t := by
  have c (x : Object) : cash x = true ↔ ∃ k, x = .money k := by cases x <;> simp [cash]
  have a (x : Object) : thing x = true ↔ ∃ k, x = .thing k := by cases x <;> simp [thing]
  have w (v : Reading) : whole v = true ↔ v = .whole := by cases v <;> simp [whole]
  simp only [shape,Shape,c,a,w,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    List.all_eq_true,decide_eq_true_eq,and_assoc]



def covered (h : Book) (n : Nat) (s : Bool) (t : Moment) :=
  let p := h.paper
  let f := h.file
  p.grant == f.g && p.grant.debt == f.p.bond && p.grant.representative == f.p.named &&
    valid f.p.bond.units p.terms && inside p n &&
    (List.range (funds f h.receipts s t).credited).all (inside p)

def Covered (h : Book) (n : Nat) (s : Bool) (t : Moment) :=
  let p := h.paper
  let f := h.file
  p.grant = f.g ∧ p.grant.debt = f.p.bond ∧ p.grant.representative = f.p.named ∧
    Valid f.p.bond.units p.terms ∧ Written p n ∧
    ∀ i, i < (funds f h.receipts s t).credited → Written p i

theorem covered_iff (h n s t) : covered h n s t = true ↔ Covered h n s t := by
  simp [covered,Covered,valid_iff,inside_iff,List.all_eq_true,Dogma.Overdue.Parts.range,and_assoc]

def check (h : Book) (n : Nat) (s : Bool) (t : Moment) :=
  journal h.file h.receipts t && compatible h.file n t &&
  h.file.p.authenticSignature.allows s && complete h.reading h.file t &&
  shape h n t && covered h n s t

def Admissible (h : Book) (n : Nat) (s : Bool) (t : Moment) :=
  Journal h.file h.receipts t ∧ Fits h.file n t ∧
  h.file.p.authenticSignature.allows s = true ∧ Complete h.reading h.file t ∧
  Shape h n t ∧ Covered h n s t

theorem check_iff (h n s t) : check h n s t = true ↔ Admissible h n s t := by
  simp only [check,Admissible,Bool.and_eq_true,journal_iff,compatible_iff,complete_iff,
    shape_iff,covered_iff,and_assoc]

def run (h : Book) (n : Nat) (s : Bool) (t : Moment) : Option Decision :=
  if check h n s t then some (rule h n s t) else none

theorem run_iff (h n s t a) :
    run h n s t = some a ↔ Admissible h n s t ∧ Law h n s t a := by
  rw [←check_iff,←rule_iff]
  unfold run
  split <;> simp_all

theorem refused_iff (h n s t) : run h n s t = none ↔ ¬Admissible h n s t := by
  simp [run,←check_iff]

theorem applicable_iff (h n s t) : (∃ a, run h n s t = some a) ↔ Admissible h n s t := by
  rw [←check_iff]
  unfold run
  split <;> simp_all



theorem payments (h n s t a) (obs : run h n s t = some a) :
    a.potential.money = balance (Company.proposed h.file.p) t
      (h.receipts.filter fun x => authority h.file x s) ∧
    ∀ x ∈ seen h.receipts t,
      Recipient.routed .author (Company.file h.file.p (authority h.file x s)) x [] t =
        some (credit h.file x t s) := by
  obtain ⟨ok,law⟩ := (run_iff ..).mp obs
  have m : funds h.file h.receipts s t = a.potential.money := (settle_iff ..).mpr law.1
  refine ⟨m.symm.trans (balance_eq _ _ _ _ ok.1),?_⟩
  intro x hx
  obtain ⟨mem,d⟩ := List.mem_filter.mp hx
  exact routed _ _ _ _ (ok.1.2.2.2 x mem) d

theorem residual_iff (h n s t a) (obs : run h n s t = some a) :
    openAt (h.dates s t) n t = true ↔ a.potential.money.credited ≤ n := by
  obtain ⟨ok,law⟩ := (run_iff ..).mp obs
  have m : funds h.file h.receipts s t = a.potential.money := (settle_iff ..).mpr law.1
  have bound := ok.2.1.2.1
  rw [ok.2.1.1] at bound
  rw [Book.dates,open_iff _ _ _ _ _ ok.2.1.1,m,and_iff_left bound]

theorem moves_iff (h n s t a) (obs : run h n s t = some a) (m : Step) :
    m ∈ a.potential.steps ↔
    a.potential.money.credited ≤ n ∧ Entitled h.reading h.file n t ∧
      (m = .defer ∨ m = .ask .fromPrincipal ∨ m = .ask .sealed) := by
  have eq := (actions_iff ..).mpr ((run_iff ..).mp obs).2.2.1
  rw [←eq,step_iff,Permitted,residual_iff _ _ _ _ _ obs,and_assoc]



theorem waiting_iff (h n s t a) (obs : run h n s t = some a)
    (law : h.file.p.lawException = false) (direct : h.file.p.handedByPrincipal = false)
    (named : h.file.p.named ∉ h.file.p.agreementNames) :
    Step.defer ∈ a.potential.steps ↔
      a.potential.money.credited ≤ n ∧ ¬ Confirmed h.reading h.file n t := by
  have ok := ((run_iff ..).mp obs).1
  have doc := ok.1.1
  have face : Face h.file t := by
    rcases ok.2.1.2.2 with g|g
    · exact g.2.1
    · simp [doc] at g
  simp [moves_iff _ _ _ _ _ obs,Entitled,doc,face,law,direct,named]



theorem choices_iff (h n s t) :
    (∃ a, run h n s t = some a ∧
      a.potential.steps = [.defer,.ask .fromPrincipal,.ask .sealed]) ↔
    Admissible h n s t ∧ (funds h.file h.receipts s t).credited ≤ n ∧
    h.file.p.lawException = false ∧ h.file.p.handedByPrincipal = false ∧
    h.file.p.named ∉ h.file.p.agreementNames ∧ ¬Confirmed h.reading h.file n t := by
  constructor
  · rintro ⟨a,obs,list⟩
    have mem : Step.defer ∈ a.potential.steps := by rw [list]; exact .head _
    obtain ⟨ok,law⟩ := (run_iff ..).mp obs
    have m : funds h.file h.receipts s t = a.potential.money := (settle_iff ..).mpr law.1
    obtain ⟨lo,⟨_,_,exceptions⟩,_⟩ := (moves_iff _ _ _ _ _ obs _).mp mem
    exact ⟨ok,m.symm ▸ lo,exceptions⟩
  · rintro ⟨ok,lo,l,d,k,absent⟩
    obtain ⟨a,obs⟩ := (applicable_iff ..).mpr ok
    have law := ((run_iff ..).mp obs).2
    have m : funds h.file h.receipts s t = a.potential.money := (settle_iff ..).mpr law.1
    have mem := (waiting_iff _ _ _ _ _ obs l d k).mpr ⟨m ▸ lo,absent⟩
    rcases law.2.1 with yes|no
    · exact ⟨a,obs,yes.2⟩
    · simp [no.2] at mem

def protection (h : Book) (n : Nat) (s : Bool) (t : Moment) :=
  (run h n s t).bind Decision.protection

theorem evidence_iff (h n s t z) :
    protection h n s t = some z ↔ Admissible h n s t ∧ AtIssue h n s t ∧
      (z = true ↔ Grounds h n s t) := by
  unfold protection run
  split
  next good => simp only [Option.bind,protection_iff,Protection,(check_iff ..).mp good,true_and]
  next bad => simp [←check_iff,bad]

theorem granted_iff (h n s t) :
    protection h n s t = some true ↔ Admissible h n s t ∧
    ¬ Statements.Conflict h.file n t h.statements ∧
    (∃ c ∈ h.statements, Current h.file n t c) ∧
    Overdue (h.dates s t) n t ∧ Entitled h.reading h.file n t ∧
    (h.needReady = true → Ready h.file h.gaps t) := by
  simp only [evidence_iff,AtIssue,Attested,Grounds,Permitted,true_iff,and_assoc]
  exact ⟨fun ⟨a,b,c,d,_,e,g⟩ => ⟨a,b,c,d,e,g⟩,fun ⟨a,b,c,d,e,g⟩ => ⟨a,b,c,d,d.1,e,g⟩⟩

theorem denied_iff (h n s t) :
    protection h n s t = some false ↔
      Admissible h n s t ∧ AtIssue h n s t ∧ ¬ Grounds h n s t := by
  simp [evidence_iff]

theorem unresolved_iff (h n s t) :
    protection h n s t = none ↔ ¬(Admissible h n s t ∧ AtIssue h n s t) := by
  unfold protection run
  split
  next good => simp only [Option.bind,protection_iff,Protection,(check_iff ..).mp good,true_and]
  next bad => simp [←check_iff,bad]

theorem disputed (h n s t) (c : Statements.Conflict h.file n t h.statements) :
    protection h n s t = none :=
  (unresolved_iff ..).mpr fun a => a.2.1.1 c



theorem byFinding (h n s t) :
    protection h n s t =
      if Statements.contrary (Statements.values h.file n t h.statements) then none
      else if h.statements.any (facts h.file n t) && lateDebt (h.dates s t) n t then
        ((run h n s t).map Decision.potential).map fun y => decide (y.delay = some false)
      else none := by
  have key : (Statements.account h.file n t h.statements == .yes) =
      (!Statements.contrary (Statements.values h.file n t h.statements) &&
       h.statements.any (facts h.file n t)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,Statements.affirmative,Bool.and_eq_true,Bool.not_eq_true',
      ←Bool.not_eq_true,Statements.conflict,List.any_eq_true,facts_iff]
  unfold protection run
  cases check h n s t <;> simp only [rule,forecast,key,Bool.false_eq_true,if_false,if_true,
    Option.bind,Option.map,Option.some.injEq]
  all_goals
    cases Statements.contrary (Statements.values h.file n t h.statements) <;>
    cases h.statements.any (facts h.file n t) <;>
    cases lateDebt (h.dates s t) n t <;> cases shield h n t <;> rfl

theorem single_iff (h n s t x) (one : h.receipts = [x]) (div : h.paper.divisible = .yes) :
    Admissible h n s t ↔ ScopeOf h.paper h.file x n s t ∧
      Applicable h.reading h.file x n s t := by
  have shapeOk : Shape h n t := by
    refine .inl ⟨div,.inl ?_⟩
    cases v : x.time.through t <;> simp [one,seen,v]
  simp only [Admissible,shapeOk,true_and,Covered,one,journal_single,funds_single,ScopeOf,
    Applicable,div,and_assoc,and_comm,and_left_comm]



theorem single_read (h n s t x) (one : h.receipts = [x]) (div : h.paper.divisible = .yes) :
    (run h n s t).map Decision.potential =
    read h.paper h.reading h.needReady h.file x h.gaps n s t := by
  by_cases ok : Admissible h n s t
  · obtain ⟨a,b⟩ := (single_iff _ _ _ _ _ one div).mp ok
    simp only [run,(check_iff ..).mpr ok,if_true,Option.map,rule,forecast,actions,
      Book.dates,one,calendar_single,funds_single,shield,Presented.read,(fits_iff ..).mpr a,
      analyze,(eligible_iff ..).mpr b,Ranges.outcome]
    cases h.reading <;> rfl
  · have no := mt (single_iff _ _ _ _ _ one div).mpr ok
    rw [(refused_iff ..).mpr ok,(refused ..).mpr no]
    rfl

theorem single_protection (h n s t x) (one : h.receipts = [x]) (div : h.paper.divisible = .yes) :
    protection h n s t =
    Statements.protection h.paper h.reading h.needReady h.file x h.gaps n s t h.statements := by
  rw [byFinding,single_read _ _ _ _ _ one div,Book.dates,one,calendar_single]
  rfl



theorem unrelated (h n s t c) (other : ¬Statements.About h.file n t c) :
    run {h with statements := c :: h.statements} n s t = run h n s t := by
  have eq : Statements.values h.file n t (c :: h.statements) =
      Statements.values h.file n t h.statements := by
    simp only [Statements.About] at other
    simp [Statements.values,List.filter_cons,and_assoc,other]
  simp only [run,rule,Statements.account,eq]
  rfl



theorem otherNotice (h n s t) (a : Company.Notice)
    (other : a.document ≠ h.file.g.document ∨ a.entry.what.who ≠ h.file.p.named ∨
      a.entry.what.forKey ≠ h.file.p.bond.key ∨ ¬Hits h.reading n a)
    (old : Admissible h n s t)
    (new : Admissible {h with file.notices := a :: h.file.notices} n s t) :
    run {h with file.notices := a :: h.file.notices} n s t = run h n s t := by
  let f := {h.file with notices := a :: h.file.notices}
  have absent : ¬(Hits h.reading n a ∧ Reply h.file t a) := by
    rintro ⟨hit,d,_,_,_,_,_,_,who,k,_⟩
    rcases other with v|v|v|v
    · exact v d
    · exact v who
    · exact v k
    · exact v hit
  have same : Confirmed h.reading f n t ↔ Confirmed h.reading h.file n t := by
    change (∃ u ∈ a :: h.file.notices, Hits h.reading n u ∧ Reply h.file t u) ↔ _
    simp only [Confirmed,List.mem_cons]
    constructor
    · rintro ⟨u,rfl|m,g⟩
      · exact (absent g).elim
      · exact ⟨_,m,g⟩
    · rintro ⟨u,m,g⟩
      exact ⟨u,.inr m,g⟩
  have eq : canDefer (focus h.reading f n) t = canDefer (focus h.reading h.file n) t := by
    apply Bool.eq_iff_iff.mpr
    rw [canDefer_iff,canDefer_iff,Ranges.right_iff,Ranges.right_iff,Entitled,Entitled,same]
    rfl
  have sums (es : Log) : total f s t es = total h.file s t es := by
    induction es with
    | nil => rfl
    | cons x xs ih => rw [total,total,ih]; rfl
  have dates (es : Log) (k : Nat) : marks f s t k es = marks h.file s t k es := by
    induction es generalizing k with
    | nil => rfl
    | cons x xs ih => simp only [marks,ih]; rfl
  dsimp only [f] at eq sums dates
  simp only [run,(check_iff ..).mpr old,(check_iff ..).mpr new,if_true,rule,
    forecast,actions,menu,shield,Book.dates,calendar,funds,sums,dates,eq]
  rfl



theorem protectedAt (h n s t a) (obs : run h n s t = some a) :
    a.protection = some true ↔ Attested h n t ∧ Overdue (h.dates s t) n t ∧
      Step.defer ∈ a.potential.steps ∧ (h.needReady = true → Ready h.file h.gaps t) := by
  obtain ⟨ok,law⟩ := (run_iff ..).mp obs
  have p : protection h n s t = a.protection := by rw [protection,obs]; rfl
  have m := (actions_iff ..).mpr law.2.1
  simp only [←p,evidence_iff,ok,true_and,true_iff,AtIssue,Grounds,←m,step_iff,true_or,
    and_true,and_assoc]

theorem closed (h n s t a) (obs : run h n s t = some a)
    (paid : n < a.potential.money.credited) :
    a.potential.steps = [] ∧ a.potential.delay = some false ∧ a.protection = none := by
  have shut := mt (residual_iff _ _ _ _ _ obs).mp (Nat.not_le_of_gt paid)
  have no : ¬ Overdue (h.dates s t) n t := fun u => shut u.1
  have law := ((run_iff ..).mp obs).2
  obtain ⟨d,e,g⟩ := law.2.2.1
  have off := Bool.eq_false_iff.mpr (fun v => no (g.mp v).1)
  have clear : protection h n s t = none :=
    (unresolved_iff ..).mpr fun u => no u.2.2
  rw [protection,obs] at clear
  refine ⟨?_,e.trans (congrArg some off),clear⟩
  rcases law.2.1 with yes|neg
  · exact (shut yes.1.1).elim
  · exact neg.2

abbrev Query := Nat × Moment

def series (h : Book) (qs : List Query) :=
  h.file.p.authenticSignature.options.map fun s =>
    (s,qs.map fun q => run h q.1 s q.2)

def Matches (h : Book) (s : Bool) : List Query → List (Option Decision) → Prop
  | [], [] => True
  | (n,t)::qs, none::ys => ¬Admissible h n s t ∧ Matches h s qs ys
  | (n,t)::qs, some a::ys => (Admissible h n s t ∧ Law h n s t a) ∧ Matches h s qs ys
  | _, _ => False

theorem series_iff (h qs s ys) : (s,ys) ∈ series h qs ↔
    h.file.p.authenticSignature.allows s = true ∧ Matches h s qs ys := by
  have aligned : qs.map (fun q => run h q.1 s q.2) = ys ↔ Matches h s qs ys := by
    induction qs generalizing ys with
    | nil => cases ys <;> simp [Matches]
    | cons q qs ih =>
      cases q
      cases ys with
      | nil => simp [Matches]
      | cons y ys =>
        cases y <;> simp only [Matches,List.map_cons,List.cons.injEq,ih,run_iff,refused_iff]
  rw [←aligned]
  simp only [series,List.mem_map,Evidence.option_iff,Prod.mk.injEq]
  exact ⟨by rintro ⟨_,a,rfl,b⟩; exact ⟨a,b⟩,fun v => ⟨_,v.1,rfl,v.2⟩⟩

end Dogma.WaitingHistory
