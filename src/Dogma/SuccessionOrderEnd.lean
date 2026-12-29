import Dogma.SuccessionOrder
import Dogma.PersonalDeath



set_option autoImplicit false
namespace Dogma.SuccessionOrder
open Personal Personal.Promise Personal.Transfer.Inheritance.File
open Personal.Transfer.Collateral.Damage Current ContinuationThing
open Obligations.Surety (Route)



def notice (e : Data) (t : Moment) : Death.Notice :=
  ⟨e.death,⟨.yes,Evidence.ofOption (some e.nature.debtor.personal),
    Evidence.ofOption (some e.nature.debtor.otherwise)⟩,t⟩

theorem state_iff (h : History) (e : Data) :
    Death.state h.source (notice e h.cut) h.cut = .established .ended ↔
      h.original.debtor = e.death.who ∧ e.death.happened.through h.cut = true ∧
      (e.nature.debtor.personal = true ∨ e.nature.debtor.otherwise = true) := by
  have now : h.cut.through h.cut = true := by simp [Moment.through_iff]
  have eq : Death.state h.source (notice e h.cut) h.cut =
      .established (Mortal.phase h.original e.nature .debtor e.death h.cut true) := by
    simp only [Death.state,notice,now,if_true]
    cases a : e.nature.debtor.personal <;> cases b : e.nature.debtor.otherwise <;>
      simp only [Mortal.alternatives,Evidence.ofOption,Mortal.unique,Mortal.phase,
        Mortal.permits,Mortal.strict,Mortal.nature,a,b] <;> rfl
  rw [eq,Mortal.Answer.established.injEq,Mortal.ends]
  simp only [Mortal.party,Mortal.nature,true_and]



def atDeath (h : History) (e : Data) : History :=
  {h with cut := e.death.happened, xs := ⟨h.xs.prior,[]⟩}

def initial (h : History) (e : Data) : Party :=
  ⟨h.original.debtor,e.death.happened,e.death.happened⟩

def lossAt (h : History) (e : Data) : Option Death.Stop :=
  if h.form == .ordinary && e.paid.isEmpty && h.cut.through e.known &&
      recorded (atDeath h e) (initial h e)
  then Death.stop h.cover h.source (notice e h.cut) h.xs.prior h.cut else none

def PersonalEnd (h : History) (e : Data) (s : Death.Stop) :=
  h.form = .ordinary ∧ e.paid = [] ∧ h.cut.through e.known = true ∧
  Record (atDeath h e) (initial h e) ∧
  Death.events h.source (notice e h.cut) h.xs.prior h.cut = true ∧
  Death.inForce h.cover h.source (notice e h.cut) = true ∧
  (h.original.debtor = e.death.who ∧ e.death.happened.through h.cut = true ∧
    (e.nature.debtor.personal = true ∨ e.nature.debtor.otherwise = true)) ∧
  ∃ u, Received h.original h.cut h.xs.prior u ∧ u < h.original.units ∧
    s = ⟨h.original.key,h.deed.id,e.death.happened,h.original.units-u⟩

theorem lossAt_iff (h e s) : lossAt h e = some s ↔ PersonalEnd h e s := by
  have empty : e.paid.isEmpty = true ↔ e.paid = [] := by cases e.paid <;> simp [List.isEmpty]
  have test (b : Bool) (x : Option Death.Stop) :
      (if b then x else none) = some s ↔ b = true ∧ x = some s := by cases b <;> simp
  simp only [lossAt,PersonalEnd,test,Bool.and_eq_true,beq_iff_eq,empty,recorded_iff,
    Death.stopped,state_iff,and_assoc]
  rfl

theorem independent (h e a) : lossAt h {e with accepted := a} = lossAt h e := rfl

def loss (h : History) : Option Death.Stop :=
  match h.event with
  | .death e => lossAt h e
  | _ => none

def Extinct (h : History) (s : Death.Stop) :=
  ∃ e, h.event = .death e ∧ PersonalEnd h e s

theorem loss_iff (h s) : loss h = some s ↔ Extinct h s := by
  cases ev : h.event <;> simp [loss,Extinct,ev,lossAt_iff]

theorem neither {h : History} {e : Data} {s : Death.Stop}
    (ev : h.event = .death e) (endAt : PersonalEnd h e s) :
    (∀ k, Mortal.permits e.nature .debtor k = false) ∧
    Mortal.acquire (Ledger.estate h.i e h.xs) e.accepted h.cut e.known true = none ∧
    locate h = none ∧ inspect h = none ∧ 0 < s.remaining := by
  obtain ⟨_,_,_,_,_,_,⟨_,_,link⟩,u,_,lt,rfl⟩ := endAt
  have no : Mortal.acquire (Ledger.estate h.i e h.xs) e.accepted h.cut e.known true = none := by
    cases ac : Mortal.acquire (Ledger.estate h.i e h.xs) e.accepted h.cut e.known true with
    | none => rfl
    | some b =>
      obtain ⟨⟨_,_,_,_,a,d,_⟩,_⟩ := (Principal.inherited_iff (Ledger.estate h.i e h.xs) _ _ _ _).mp ⟨rfl,ac⟩
      change e.nature.debtor.personal = false at a
      change e.nature.debtor.otherwise = false at d
      simp [a,d] at link
  have miss : locate h = none := by simp [locate,ev,no]
  exact ⟨(Mortal.neither ..).mpr link,no,miss,by simp [inspect,miss],Nat.sub_pos_of_lt lt⟩



inductive Finding where
  | live (z : Account)
  | performed (z : Account)
  | personal (s : Death.Stop)
  deriving Repr, DecidableEq

def finding (h : History) : Option Finding :=
  match inspect h with
  | some z => some (if z.left = 0 then .performed z else .live z)
  | none => (loss h).map Finding.personal

def Meaning (h : History) : Finding → Prop
  | .live z => Transmitted h z ∧ 0 < z.left
  | .performed z => Transmitted h z ∧ z.left = 0
  | .personal s => Extinct h s

theorem finding_iff (h f) : finding h = some f ↔ Meaning h f := by
  cases f with
  | personal s =>
    simp only [Meaning,finding]
    cases a : inspect h with
    | none => simp [loss_iff]
    | some z =>
      have no : ¬ Extinct h s := by
        rintro ⟨e,ev,k⟩
        rw [(neither ev k).2.2.2.1] at a
        contradiction
      by_cases u : z.left = 0 <;> simp [u,no]
  | live z | performed z =>
    simp only [Meaning,finding,←inspect_iff]
    cases inspect h with
    | none => cases loss h <;> simp
    | some w =>
      by_cases u : w = z
      · subst w
        by_cases eq : z.left = 0 <;> simp [eq,Nat.pos_iff_ne_zero]
      · by_cases eq : w.left = 0 <;> simp [eq,u]

theorem unresolved_iff (h) : finding h = none ↔
    (¬ ∃ z, Transmitted h z) ∧ (¬ ∃ s, Extinct h s) := by
  simp only [←inspect_iff,←loss_iff,finding]
  cases inspect h <;> cases loss h <;> simp


def status (h : History) : Option (Route × Finding) :=
  (finding h).map (h.deed.route, ·)

theorem status_iff (h r f) : status h = some (r,f) ↔ r = h.deed.route ∧ Meaning h f := by
  rw [←finding_iff,status]
  cases finding h <;> simp [eq_comm (a:=r)]

def retained (h : History) := (inspect h).bind fun z => if 0 < z.left then some z else none

theorem retained_iff (h z) : retained h = some z ↔ Meaning h (.live z) := by
  simp only [retained,Meaning,←inspect_iff]
  cases inspect h with
  | none => simp
  | some w =>
    by_cases u : w = z
    · subst w; simp [Nat.pos_iff_ne_zero]
    · simp [u]

theorem oldRetained (h : History) (s : h.deed.route = .solidary) :
    retained h = preserved h := by rw [retained,preserved,legacy h s]

theorem sameFinding (h r) : finding (withRoute h r) = finding h := by
  have e : loss (withRoute h r) = loss h := by
    cases k : h.event <;> simp only [loss,withRoute,k] <;> rfl
  rw [finding,finding,sameBalance,e]

theorem mode (h r) : status (withRoute h r) = (finding h).map (r, ·) := by
  rw [status,sameFinding]; rfl

theorem performed_iff (h z) : finding h = some (.performed z) ↔
    Transmitted h z ∧ h.first + h.last z.party = h.subject.units := by
  rw [finding_iff,Meaning]
  exact and_congr_right fun a => (conserved ((inspect_iff ..).mpr a)).2.2.2.2.2.1



theorem foreignDelivery {h : History} {p : Party} {x : Item Delivery}
    (a : Authority h p) (m : x ∈ h.xs.later) (other : x.what.giver ≠ p.now) :
    finding h = none := by
  have id := (locate_iff ..).mpr a
  rw [unresolved_iff]
  constructor
  · rintro ⟨z,t⟩
    have who := Option.some.inj (((locate_iff ..).mpr t.1).symm.trans id)
    have k := (conserved ((inspect_iff ..).mpr t)).2.2.2.2.2.2 x m
    exact other (k.1.trans (congrArg Party.now who))
  · rintro ⟨_,e,ev,u⟩
    rw [(neither ev u).2.2.1] at id
    contradiction

end Dogma.SuccessionOrder
