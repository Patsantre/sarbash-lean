import Dogma.AgreementCap
import Dogma.ForfeitSource





set_option autoImplicit false
namespace Dogma.Redress.Cap.Agreement
open Intent (File Severance Unproved)

structure OtherTerm where
  head : Other
  proposed : Nat
  fixed : Option (Scope × Nat)
  includesIntent : Bool
  otherBar : Bool
  deriving DecidableEq, Repr




def clause (x : File) (a : OtherTerm) : Clause :=
  {x.terms with cap:=a.proposed,intent:=a.includesIntent,otherBar:=a.otherBar}

def less (e : Entry) (a : OtherTerm) :=
  a.fixed.any fun p =>
    (p.1==Scope.kind e.kind ||
      (p.1==Scope.breach e.kind e.incident.kind && e.incident.kind != Breach.none)) &&
      decide (a.proposed<p.2)

def OtherBan (x : File) (r : Reach) (a : OtherTerm) :=
  Earlier x.entry x.terms ∧ Personal r x.terms ∧
    ∃ s n, a.fixed=some (s,n) ∧ Specific x.entry s ∧ a.proposed<n

def forbidden (x : File) (r : Reach) (a : OtherTerm) :=
  before x.entry x.terms && protectedCase r x.terms && less x.entry a

theorem forbidden_iff (x r a) : forbidden x r a=true ↔ OtherBan x r a := by
  have p : ∀ e, less e a=true ↔
      ∃ s n, a.fixed=some (s,n) ∧ Specific e s ∧ a.proposed<n := by
    intro e
    cases h : a.fixed with
    | none => simp [h,less,Option.any]
    | some z =>
      cases z
      simp [h,less,Option.any,Specific]
      exact ⟨fun p => ⟨_,_,⟨rfl,rfl⟩,p⟩,fun ⟨_,_,⟨rfl,rfl⟩,p⟩ => p⟩
  simp only [forbidden,OtherBan,Bool.and_eq_true,earlier_iff,p,and_assoc]
  simp [Personal,protectedCase]

structure Check where
  measure : Other
  status : Effect
  text401 : Bool
  independent : Bool
  mandatory : List Key
  available : Bool
  deriving DecidableEq, Repr

def check (x : File) (f : Register) (r : Reach) (v : Severance) (i : Bool) (a : OtherTerm) :=
  let c := clause x a
  let d := Intent.adjusted {x with terms:=c} v i
  let w := Head.separate a.head
  let hit := forbidden x r a
  Check.mk a.head (response hit) (void401 x.entry c) a.otherBar (reasons f x.entry c w)
    (!hit && !void401 x.entry d && !d.otherBar && clear f x.entry c w)

def compareForms (x f r v z) (a : OtherTerm) :=
  (evaluate x f r v z).map fun o => (o,check x f r v o.finding.intentionalBranch a)

theorem paired (x f r v z a o k) :
    (o,k) ∈ compareForms x f r v z a ↔
    Report x f r v z o ∧ k=check x f r v o.finding.intentionalBranch a := by
  simp only [compareForms,List.mem_map,evaluate_iff,Prod.mk.injEq]
  exact ⟨fun ⟨_,p,rfl,m⟩ => ⟨p,m.symm⟩,fun ⟨p,m⟩ => ⟨o,p,rfl,m.symm⟩⟩

theorem separateStatus (x f r v i a) :
    let k := check x f r v i a
    (k.status=.void ↔ OtherBan x r a) ∧ k.status≠.voidable ∧
    (k.status=.void → k.available=false) ∧
    (∀ id, id ∈ k.mandatory ↔
      ∃ b ∈ f.rows, Blocks x.entry (clause x a) (.separate a.head) b ∧ b.id=id) := by
  dsimp only
  rw [← forbidden_iff]
  refine ⟨?_,?_,?_,fun _ => reason_iff ..⟩ <;>
    cases h : forbidden x r a <;> simp [check,h,response]

theorem separateUse (x f r v i a) :
    (check x f r v i a).available=true ↔
      ¬ OtherBan x r a ∧ a.otherBar=false ∧
      (∀ b ∈ f.rows, ¬ Blocks x.entry (clause x a) (.separate a.head) b) ∧
      (i=true → a.includesIntent=true) ∧
      (Text401 x.entry (clause x a) → v=.part ∧ i=false) := by
  have extra : clear f x.entry (clause x a) (.separate a.head)=true ↔
      ∀ b ∈ f.rows, ¬Blocks x.entry (clause x a) (.separate a.head) b := by
    rw [(checks ..).1,← Bool.not_eq_true,veto_iff]
    simp
  have h : void401 x.entry (Intent.adjusted {x with terms:=clause x a} v i) =
      (void401 x.entry (clause x a) && i) := by
    simp only [void401,Intent.adjusted,Bool.and_assoc]
    rfl
  simp only [check,Bool.and_eq_true,h,extra,← forbidden_iff,← text_iff]
  have t : (Intent.adjusted {x with terms:=clause x a} v i).otherBar =
      (a.otherBar || (i && !a.includesIntent) || (v==Severance.whole && void401 x.entry (clause x a))) := rfl
  rw [t]
  cases v <;> cases i <;> cases void401 x.entry (clause x a) <;>
    simp [and_assoc,and_left_comm,and_comm]




open Forfeit (Trigger matchesBreach)
open Forfeit.Writing (Offer samePaper Valid Reading)
open Forfeit.Law (Statute Ruling observed within project decideCase)
open Forfeit.Law.File.Source (uniform)

theorem subjects (a : Offer) (d k l g) (h : observed l k=some g) :
    Valid (project a d g) d g ↔
    a.debtor=⟨d.debtor,true⟩ ∧ a.creditor=⟨d.creditor,true⟩ ∧
    (∃ p ∈ a.subject, p.1=d ∧ matchesBreach p.2 k l=true) ∧
    a.form≠.oral ∧ a.other=true := by
  rw [Forfeit.Law.covered_iff]
  simp only [Forfeit.kind,Forfeit.Law.within_iff _ _ _ _ h]

def Document (x : File) (s : Statute) (a : Offer) (l : Bool) (g : Trigger) :=
  let t := x.entry.incident
  observed l t.kind=some g ∧ s.subject=t.debt ∧ matchesBreach s.cause t.kind l=true ∧
  a.debtor=⟨t.debt.debtor,true⟩ ∧ a.creditor=⟨t.debt.creditor,true⟩ ∧
  (∃ p ∈ a.subject, p.1=t.debt ∧ matchesBreach p.2 t.kind l=true) ∧
  a.form≠.oral ∧ a.other=true ∧ x.terms.signed.earlier t.event=true

theorem binding_iff (x s a l g) : Terms.binding x s a l g ↔ Document x s a l g := by
  simp only [Terms.binding,Document]
  apply and_congr_right
  intro h
  simp only [subjects _ _ _ _ _ h,Forfeit.Law.within_iff _ _ _ _ h,Forfeit.kind,and_assoc]

def rates (x f r v z s a l w) :=
  if closed f && samePaper a && uniform a then
    Terms.pairs (prepared x f) r v z s a l w
  else []



theorem rates_iff (x f r v z s a l w h m) :
    (h,m) ∈ rates x f r v z s a l w ↔
    Report x f r v z (annotate x f r v h) ∧
    samePaper a=true ∧ uniform a=true ∧ s.higher≠.conflict ∧
    ∃ g, Document x s a l g ∧
      m ∈ decideCase w (some s) (some a) x.entry.incident.debt g .yes := by
  rw [← evaluate_iff]
  have inj (p : Intent.Ruling) : annotate x f r v p=annotate x f r v h ↔ p=h :=
    ⟨fun k => congrArg Answer.finding k, fun k => by rw [k]⟩
  have ev : annotate x f r v h ∈ evaluate x f r v z ↔
      closed f=true ∧ h ∈ Intent.views (prepared x f) r v z := by
    cases q : closed f <;> simp [evaluate,q,List.mem_map,inj]
  rw [ev]
  constructor
  · intro q
    unfold rates at q
    split at q
    · next yes =>
      simp only [Bool.and_eq_true] at yes
      have j : h ∈ Intent.views (prepared x f) r v z := by
        unfold Terms.pairs at q
        cases t : observed l (prepared x f).entry.incident.kind with
        | none => simp [t] at q
        | some g =>
          simp only [t] at q
          split at q
          · rw [Dogma.Joint.collect] at q
            obtain ⟨p,u,d⟩ := q
            obtain ⟨_,_,e⟩ := List.mem_map.mp d
            cases e
            exact u
          · cases q
      have can := canonical _ _ _ _ _ j
      rw [can] at q
      obtain ⟨_,ok,g,u,b⟩ := (Terms.linked ..).mp q
      exact ⟨⟨yes.1.1,j⟩,yes.1.2,yes.2,ok,g,(binding_iff ..).mp u,b⟩
    · cases q
  · rintro ⟨⟨p,q⟩,u,d,k,g,j,b⟩
    simp only [rates,p,u,d,Bool.and_self,if_true]
    have can := canonical _ _ _ _ _ q
    rw [can]
    exact (Terms.linked ..).mpr ⟨by rw [← can]; exact q,k,g,(binding_iff ..).mpr j,b⟩

theorem tariff (x f r v z s a l w h m)
    (q : (h,m) ∈ rates x f r v z s a l w)
    (low : a.tariff.boundedBy s.minimum=true)
    (strict : s.minimum.boundedBy a.tariff=false) :
    m=(if w=Reading.author then Forfeit.Law.floor s.minimum else Ruling.reductionOpen) := by
  obtain ⟨_,_,_,_,g,doc,k⟩ := (rates_iff ..).mp q
  obtain ⟨_,p,u,d,_⟩ := (binding_iff ..).mpr doc
  rcases (Forfeit.Law.byAgreement _ _ _ _ _ _ p u d).mp k with j|j
  · rw [← j.2]
    cases w <;> simp [Forfeit.Law.compare,low,strict]
  · simp [low] at j

end Dogma.Redress.Cap.Agreement
