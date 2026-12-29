import Dogma.FormerAccrual

set_option autoImplicit false
namespace Dogma.FormerAccrual
open Personal.Amend.FormerRate Personal.Amend.FormerRate.Period
open Personal.Amend.FormerRate.Period.Portions
open Obligations.Surety (Component)



structure SameBase (f : File) : Prop where
  principal : f.new.edition.price.principal = f.old.edition.price.principal
  start : f.new.firstDay = f.old.firstDay
  extra : f.revisedExtra = f.originalExtra

structure OnlyRate (f : File) extends SameBase f : Prop where
  sameEnd : f.new.edition.price.due = f.old.edition.price.due
  higher : f.old.edition.price.percent < f.new.edition.price.percent

structure OnlyTerm (f : File) extends SameBase f : Prop where
  sameRate : f.new.edition.price.percent = f.old.edition.price.percent
  later : f.old.edition.price.due < f.new.edition.price.due

theorem unchanged (f : File) (h : SameBase f) (c : Component) (i : c ≠ .interest) :
    Personal.Volume.net (prior f) c = Personal.Volume.net (offered f) c ∧
    before f c = after f c := by
  have u : Personal.Volume.net (prior f) c = Personal.Volume.net (offered f) c := by
    cases c <;> simp_all [Personal.Volume.net,prior,offered,attach,Text.parts,h.principal,h.extra]
  exact ⟨u,by simp only [before,after,Personal.Volume.slice,u]⟩


theorem rate_at (f : File) (r : RecordOK f) (h : OnlyRate f) (u : Nat) :
    newAt f u = oldAt f u + f.old.edition.price.principal *
      (f.new.edition.price.percent - f.old.edition.price.percent) * future f u := by
  have s := days f u r
  rw [h.sameEnd,h.start] at s
  have plus : daily f.new = daily f.old + f.old.edition.price.principal *
      (f.new.edition.price.percent - f.old.edition.price.percent) := by
    unfold daily
    rw [h.principal,← Nat.mul_add,Nat.add_sub_of_le (Nat.le_of_lt h.higher)]
  rw [newAt,oldAt,← s,plus,Nat.add_mul,Nat.mul_add,Nat.add_assoc]

theorem term_at (f : File) (r : RecordOK f) (h : OnlyTerm f) (u : Nat) :
    newAt f u = oldAt f u + daily f.old *
      (min u f.new.edition.price.due - f.old.edition.price.due) := by
  have same : daily f.new = daily f.old := by unfold daily; rw [h.principal,h.sameRate]
  have s : f.old.firstDay ≤ f.old.edition.price.due := r.2.2.2.2.2.2.2.2.2.1
  have t := h.later
  rw [newAt,oldAt,same,← Nat.mul_add,← Nat.mul_add,days f u r,h.start]
  congr 1
  omega

theorem rate_days (f : File) (r : RecordOK f) (h : OnlyRate f) :
    (offered f).interest = (prior f).interest +
      f.old.edition.price.principal *
        (f.new.edition.price.percent - f.old.edition.price.percent) *
        future f f.new.edition.price.due := by
  obtain ⟨o,n⟩ := at_maturity f f.new.edition.price.due (Nat.le_of_eq h.sameEnd.symm)
    (Nat.le_refl _) r
  rw [← o,← n,rate_at f r h]

theorem term_days (f : File) (r : RecordOK f) (h : OnlyTerm f) :
    (offered f).interest = (prior f).interest +
      daily f.old * (f.new.edition.price.due - f.old.edition.price.due) := by
  obtain ⟨o,n⟩ := at_maturity f f.new.edition.price.due (Nat.le_of_lt h.later)
    (Nat.le_refl _) r
  rw [← o,← n,term_at f r h,Nat.min_self]

theorem growth_iff (f : File) (h : SameBase f) :
    (∃ c, Growth f c) ↔ covers f .interest = true ∧
      (prior f).interest < (offered f).interest ∧
      (f.terms.test = .gross ∨ (prior f).interest < 1000*f.loan.cap) := by
  have one : (∃ c, Growth f c) ↔ Growth f .interest := by
    refine ⟨?_,fun e => ⟨_,e⟩⟩
    rintro ⟨c,u⟩
    by_cases e : c = .interest
    · exact e ▸ u
    unfold Growth at u
    rw [(unchanged f h c e).2] at u
    exact (Nat.lt_irrefl _ u).elim
  rw [one]
  cases k : covers f .interest <;> cases m : f.terms.test <;>
    simp [Growth,before,after,Personal.Volume.slice,Personal.Volume.net,k,price,m,File.loan] <;>
    omega

theorem rate_growth (f : File) (r : RecordOK f) (h : OnlyRate f) :
    rises f = true ↔ covers f .interest = true ∧ f.day < f.new.edition.price.due ∧
      f.new.firstDay < f.new.edition.price.due ∧
      (f.terms.test = .gross ∨ (prior f).interest < 1000*f.loan.cap) := by
  have amount : 0 < f.old.edition.price.principal := r.1.2.2.2.2.2.2
  have inc := h.higher
  have pos : 0 < f.old.edition.price.principal *
      (f.new.edition.price.percent - f.old.edition.price.percent) :=
    Nat.mul_pos amount (by omega)
  rw [rises_iff,growth_iff f h.toSameBase,rate_days f r h, Nat.lt_add_right_iff_pos,
    Nat.mul_pos_iff_of_pos_left pos]
  simp only [future,Nat.min_self]
  apply and_congr_right; intro
  rw [← and_assoc]
  apply and_congr_left; intro
  omega



def Adversity (f : File) := (∃ c, Growth f c) ∨ f.edit.row.otherHarm = true
def worse (f : File) := rises f || f.edit.row.otherHarm

theorem worse_iff (f : File) : worse f = true ↔ Adversity f := by
  rw [worse,Bool.or_eq_true,rises_iff]; rfl

theorem free_extension (f : File) (r : RecordOK f) (h : OnlyTerm f)
    (zero : f.old.edition.price.percent = 0) :
    (prior f).interest = 0 ∧ (offered f).interest = 0 ∧
    (Adversity f ↔ f.edit.row.otherHarm = true) := by
  have z : (prior f).interest = 0 := by simp [prior,attach,Text.parts,zero]
  simp [Adversity,growth_iff f h.toSameBase,term_days f r h,daily,zero,z]

inductive Ground where
  | blocked
  | consent
  | retained
  | neutral
  deriving Repr, DecidableEq

def response (f : File) (b : Bool) :=
  if b then Ground.consent else if worse f then .retained else .neutral

def papers (f : File) :=
  valid f.loan f.loan.first.day f.edit.row && matched f.edit

def Documents (f : File) :=
  Valid f.loan f.loan.first.day f.edit.row ∧
  f.edit.citedDay = Option.map (fun _ => f.edit.firstDay) f.edit.row.letter

theorem papers_iff (f : File) : papers f = true ↔ Documents f := by
  simp [papers,valid_iff,matched,Documents]

def grounds (f : File) : List Ground :=
  if !registered f then []
  else if !authorises f then [.blocked]
  else if papers f then (vote f.loan none f.edit.row).options.map (response f)
  else []

def Basis (f : File) : Ground → Prop
  | .blocked => ¬ Authority f
  | .consent => Authority f ∧ Documents f ∧ Choice f.loan none f.edit.row true
  | .retained => Authority f ∧ Documents f ∧ Choice f.loan none f.edit.row false ∧ Adversity f
  | .neutral => Authority f ∧ Documents f ∧ Choice f.loan none f.edit.row false ∧ ¬ Adversity f

theorem grounds_iff (f : File) (g : Ground) :
    g ∈ grounds f ↔ RecordOK f ∧ Basis f g := by
  have options (v : Ground) :
      v ∈ (vote f.loan none f.edit.row).options.map (response f) ↔
        (Choice f.loan none f.edit.row false ∧ response f false = v) ∨
        (Choice f.loan none f.edit.row true ∧ response f true = v) := by
    simp only [List.mem_map,vote_iff]
    constructor
    · rintro ⟨b,h⟩; cases b
      · exact .inl h
      · exact .inr h
    · rintro (h|h)
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
  simp only [grounds,← registered_iff]
  cases registered f <;> simp only [Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,
    if_false,List.not_mem_nil,false_and]
  cases ha : authorises f
  · cases g <;> simp [Basis,← authority_iff,ha]
  cases hp : papers f
  · cases g <;> simp [Basis,← authority_iff,← papers_iff,ha,hp]
  cases hw : worse f <;> cases g <;>
    simp [options,response,Basis,← authority_iff,← papers_iff,← worse_iff,ha,hp,hw]

def current (f : File) (g : Ground) : Text :=
  if g = .blocked then f.old else f.new
def backing (f : File) : Ground → Text
  | .blocked | .retained => f.old
  | .consent | .neutral => f.new

theorem coherent (f : File) (g : Ground) (ok : g ∈ grounds f) :
    debtor f = some (current f g) := by
  obtain ⟨r,b⟩ := (grounds_iff ..).mp ok
  apply (debtor_iff ..).mpr
  refine ⟨r,?_⟩
  cases g with
  | blocked => exact .inr ⟨b,rfl⟩
  | consent | retained | neutral => exact .inl ⟨b.1,rfl⟩

theorem retained_iff (f : File) :
    (∃ g ∈ grounds f, current f g = f.new ∧ backing f g = f.old) ↔
    RecordOK f ∧ Authority f ∧ Documents f ∧ Choice f.loan none f.edit.row false ∧
      ((∃ c, Growth f c) ∨ f.edit.row.otherHarm = true) := by
  constructor
  · rintro ⟨g,u,d,b⟩
    have e := (grounds_iff ..).mp u
    have neq : f.old ≠ f.new := fun k => e.1.2.2.1 (congrArg (fun t : Text => t.edition.key) k)
    cases g with
    | retained => exact e
    | blocked => exact (neq d).elim
    | consent | neutral => exact (neq b.symm).elim
  · exact fun e => ⟨.retained,(grounds_iff ..).mpr e,rfl,rfl⟩



def face (f : File) (g : Ground) : Component → Nat :=
  Personal.Volume.net (if g = .blocked then prior f else offered f)
def backingPart (f : File) : Ground → Component → Nat
  | .blocked | .retained => before f
  | .consent | .neutral => after f
def room (f : File) (g : Ground) (c : Component) :=
  min (face f g c) (backingPart f g c)

theorem component (f : File) (g : Ground) (c : Component) (n : Nat) :
    n ≤ room f g c ↔
    (n = 0 ∨ covers f c = true) ∧
    (g ≠ .blocked → n ≤ Personal.Volume.net (offered f) c) ∧
    (g = .blocked ∨ g = .retained → n ≤ Personal.Volume.net (prior f) c) := by
  cases g <;> cases k : covers f c <;>
    simp [room,face,backingPart,before,after,Personal.Volume.slice,k] <;> omega

theorem term_growth (f : File) (r : RecordOK f) (h : OnlyTerm f) :
    rises f = true ↔ covers f .interest = true ∧ 0 < f.old.edition.price.percent ∧
      (f.terms.test = .gross ∨ (prior f).interest < 1000*f.loan.cap) := by
  have p : 0 < f.old.edition.price.principal := r.1.2.2.2.2.2.2
  have t := Nat.sub_pos_of_lt h.later
  rw [rises_iff,growth_iff f h.toSameBase,term_days f r h,Nat.lt_add_right_iff_pos,
    Nat.mul_pos_iff_of_pos_right t,daily,Nat.mul_pos_iff_of_pos_left p]



theorem free_retained_iff (f : File) (r : RecordOK f) (h : OnlyTerm f)
    (zero : f.old.edition.price.percent = 0) (a : Authority f) (d : Documents f)
    (v : vote f.loan none f.edit.row = .no) :
    Ground.retained ∈ grounds f ↔ f.edit.row.otherHarm = true := by
  have c : Choice f.loan none f.edit.row false := (vote_iff ..).mp (by rw [v]; decide)
  simp only [grounds_iff,Basis,(free_extension f r h zero).2.2,r,a,d,c,true_and]

theorem legacy_start (f : File) (r : RecordOK f) (old : f.old.days ≤ 10) :
    shown (book f.terms) [f.edit] = [f.edit] ∧ startOK (book f.terms) [f.edit] = true := by
  obtain ⟨o,b,k,_,_,cut,_,_,cal⟩ := r
  have seen : shown (book f.terms) [f.edit] = [f.edit] := by
    change [f.edit].filter (fun x => decide (x.row.version.day ≤ f.loan.cut)) = _
    simp [show f.edit.row.version.day ≤ f.loan.cut from cut]
  have start : startOK (book f.terms) [f.edit] = true := by
    simp only [startOK,Bool.and_eq_true,opening_iff,Bool.not_eq_true,EventKeys.distinct_iff]
    refine ⟨⟨⟨o,decide_eq_true ⟨cal.1,cal.2.1,old⟩⟩,by change (!f.loan.advance.explicit) = true; rw [b]; rfl⟩,?_⟩
    change EventKeys.Unique [f.loan.first.key,f.edit.row.version.key]
    exact .add (by simp [k]) (.add (by simp) .nil)
  exact ⟨seen,start⟩



theorem legacy_gap (f : File) (r : RecordOK f)
    (early : f.day ≤ f.new.firstDay) (old : f.old.days ≤ 10) :
    joint f.terms [f.edit] = (none,[]) ↔ 10 < f.new.days := by
  obtain ⟨seen,start⟩ := legacy_start f r old
  obtain ⟨_,_,_,link,day,cut,due,p,cal⟩ := r
  have good : ∀ t, principal f.terms [f.edit] = some t ↔ f.new.days ≤ 10 ∧ t = f.new := by
    intro t
    rw [principal_iff,seen,and_iff_right start,Registered]
    constructor
    · rintro ⟨⟨_,_,_,_,_,_,_,n,_⟩,e⟩
      exact ⟨n,e⟩
    · rintro ⟨n,e⟩
      exact ⟨⟨link,day,cut,due,p,early,cal.2.2.1,n,trivial⟩,e⟩
  constructor
  · intro h
    have a : principal f.terms [f.edit] = none := congrArg Prod.fst h
    exact Nat.lt_of_not_ge (fun n => by
      have u := (good f.new).mpr ⟨n,rfl⟩
      rw [a] at u
      contradiction)
  · intro n
    have bad (t : Text) : principal f.terms [f.edit] ≠ some t :=
      fun h => Nat.not_le_of_lt n ((good t).mp h).1
    have a : principal f.terms [f.edit] = none := by
      cases h : principal f.terms [f.edit] with
      | none => rfl
      | some t => exact (bad t h).elim
    have b : (joint f.terms [f.edit]).2 = [] := by
      cases h : (joint f.terms [f.edit]).2 with
      | nil => rfl
      | cons z zs =>
        have m : z ∈ (joint f.terms [f.edit]).2 := by rw [h]; exact List.mem_cons_self ..
        exact (bad z.debt (Portions.coherent _ _ _ m)).elim
    exact Prod.ext a b




theorem legacy_iff (f : File) (r : RecordOK f) (d : Documents f)
    (early : f.day ≤ f.new.firstDay) (old : f.old.days ≤ 10)
    (v : vote f.loan none f.edit.row = .no) (z : State) :
    z ∈ (joint f.terms [f.edit]).2 ↔ f.new.days ≤ 10 ∧
      z = Portions.step f.terms (initial f.terms) f.edit false := by
  obtain ⟨seen,start⟩ := legacy_start f r old
  have cal : Calendar f := r.2.2.2.2.2.2.2.2
  have gate : check (book f.terms) f.loan.first.day f.edit = true ↔ f.new.days ≤ 10 := by
    rw [check_iff]
    exact ⟨fun u => u.2.2.2.1,fun u => ⟨d.1,early,cal.2.2.1,u,d.2⟩⟩
  have options : (vote f.terms.loan (stop (book f.terms) []) f.edit.row).options = [false] := by
    have e : stop (book f.terms) [] = none := by
      unfold stop endOf
      cases (book f.terms).loan.view <;> rfl
    rw [e,show vote f.terms.loan none f.edit.row = .no from v]; rfl
  change z ∈ answers f.terms [f.edit] ↔ _
  simp only [answers,seen,start,if_true,← gate]
  rw [follow,options, show (book f.terms).loan.first.day = f.loan.first.day from rfl]
  cases check (book f.terms) f.loan.first.day f.edit <;> simp [follow]

theorem legacy_retained (f : File) (r : RecordOK f) (d : Documents f)
    (early : f.day ≤ f.new.firstDay) (old : f.old.days ≤ 10)
    (v : vote f.loan none f.edit.row = .no)
    (risk : Risk f.terms (initial f.terms) f.edit) (z : State) :
    z ∈ (joint f.terms [f.edit]).2 ↔ f.new.days ≤ 10 ∧
      z.debt = f.new ∧ z.basis = f.old ∧
      z.room = min (accepted f.terms f.old) (accepted f.terms f.new) := by
  rw [legacy_iff f r d early old v,eq_comm (a := z),Portions.adverse _ _ _ _ risk]
  rfl

end Dogma.FormerAccrual
