import Dogma.GuaranteeEndTime

set_option autoImplicit false
namespace Dogma.Guarantee
namespace Autonomy


def missingAt (due known : Moment) (actual : Option Moment) : Evidence :=
  if actual.any (fun d => d.through known && d.through due) then .no
  else if due.through known then .yes else .unknown

theorem hidden (due t d) (h : Moment.through d t=false) :
    missingAt due t (some d)=missingAt due t none := by simp [missingAt,Option.any,h]
theorem objection_iff (due known actual) :
    missingAt due known actual=.yes ↔ due.through known=true ∧
      ∀ d, actual=some d → d.through known=false ∨ d.through due=false := by
  cases actual with
  | none => simp [missingAt,Option.any]
  | some d =>
    cases x : d.through due <;> cases y : d.through known <;> simp [missingAt,Option.any,x,y]

def assessed (own : Bool) (cut : Moment) (arrival : Option Moment) :=
  (outcomes .text {docs with clause:=if own then [11] else [],occurred:=missingAt ⟨14,2⟩ cut arrival} 400).map Prod.snd
theorem later :
    assessed true ⟨14,0⟩ (some ⟨14,1⟩)=[400,0] ∧
    assessed true ⟨14,0⟩ (some ⟨14,3⟩)=[400,0] ∧
    assessed true ⟨14,1⟩ (some ⟨14,1⟩)=[400] ∧
    assessed true ⟨14,2⟩ (some ⟨14,3⟩)=[0] ∧
    assessed true ⟨14,3⟩ (some ⟨14,3⟩)=[0] ∧
    assessed false ⟨14,0⟩ none=[400,400] ∧
    assessed false ⟨14,2⟩ none=[400] := by
  repeat' first | apply And.intro | rfl
end Autonomy

namespace Match

def line (last : Moment) (p : Person) (t : Moment) : List Occurrence → Bool
  | [] => true
  | d::ds => d.edge.origin==p && p != d.edge.next && t.through d.edge.stamp &&
      d.edge.stamp.through last && line last d.edge.next d.edge.stamp ds
inductive Chain (last : Moment) : Person → Moment → List Occurrence → Prop
  | nil (p t) : Chain last p t []
  | cons {p : Person} {t : Moment} {d : Occurrence} {ds} : d.edge.origin=p → p≠d.edge.next → t.through d.edge.stamp=true →
      d.edge.stamp.through last=true → Chain last d.edge.next d.edge.stamp ds →
      Chain last p t (d::ds)
theorem line_iff (last p t xs) : line last p t xs=true ↔ Chain last p t xs := by
  induction xs generalizing p t with
  | nil => exact ⟨fun _ => .nil _ _,fun _ => rfl⟩
  | cons x xs ih =>
    simp only [line,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,and_assoc,ih]
    exact ⟨fun ⟨a,b,c,d,e⟩ => .cons a b c d e,fun h => by
      cases h with | cons a b c d e => exact ⟨a,b,c,d,e⟩⟩
def outside (g : Undertaking) (xs : List Occurrence) :=
  xs.all (fun d => d.edge.next != g.parties.principal && d.edge.next != g.parties.guarantor)

def paired (g : Undertaking) (cut : Moment) (xs ys : List Occurrence) :=
  decide (cut.day ≤ g.last) && g.issued.through cut &&
    three g.parties && outside g xs && outside g ys &&
    line cut g.parties.named g.issued xs && line cut g.parties.named g.issued ys && together xs ys
theorem paired_iff (g t xs ys) : paired g t xs ys=true ↔
    t.day≤g.last ∧ g.issued.through t=true ∧
    three g.parties=true ∧
    (∀ d ∈ xs, d.edge.next≠g.parties.principal ∧ d.edge.next≠g.parties.guarantor) ∧
    (∀ d ∈ ys, d.edge.next≠g.parties.principal ∧ d.edge.next≠g.parties.guarantor) ∧
    Chain t g.parties.named g.issued xs ∧ Chain t g.parties.named g.issued ys ∧
    Many.Distinct (xs.map Occurrence.id) ∧ Many.Distinct (ys.map Occurrence.id) ∧ Embeds xs ys := by
  simp only [paired,decide_eq_true_eq,Bool.and_eq_true,line_iff,together_iff,and_assoc,
    outside,List.all_eq_true,bne_iff_ne]
def atDay (d : Nat) (o : Occurrence) := {o with edge:={o.edge with stamp:=⟨d,2⟩}}
theorem several :
    let xs := [ab 1,atDay 15 (ba 2),atDay 16 (ab 3)]
    let ys := [ab 4,atDay 15 (ba 5),atDay 16 (ab 6)]
    paired bank400 ⟨16,2⟩ xs ys=true ∧ paired bank400 ⟨16,1⟩ xs ys=false ∧
    paired bank400 ⟨16,2⟩ xs [ab 4,atDay 16 (ba 5)]=false ∧
    paired bank400 ⟨16,2⟩ xs [ab 4,atDay 16 (ab 6)]=false ∧
    paired bank400 ⟨16,2⟩ xs [ab 4,atDay 15 (ba 5),atDay 16 (ab 4)]=false ∧
    paired bank400 ⟨14,2⟩ moves deals=true := by
  repeat' first | apply And.intro | rfl
def toPerson (id who : Nat) : Occurrence := ⟨id,⟨1,who,⟨14,2⟩⟩⟩
theorem merger :
    let ok := fun k => paired bank400 ⟨14,2⟩ [toPerson 1 k] [toPerson 4 k]
    ok 2=false ∧ ok 3=false ∧ ok 4=true ∧
    paired bank400 ⟨14,2⟩ [toPerson 1 2,⟨2,⟨2,1,⟨14,2⟩⟩⟩]
      [toPerson 4 2,⟨5,⟨2,1,⟨14,2⟩⟩⟩]=false ∧
    batch [toPerson 1 2] [toPerson 4 2] true=[0,4,2] ∧
    batch [toPerson 1 3] [toPerson 4 3] true=[0,3,2] ∧
    batch [toPerson 1 4] [toPerson 4 4] true=[1,1,1] := by
  repeat' first | apply And.intro | rfl

open Obligations.IndependentGuarantee
structure MainEntry where
  right : Key
  debtor : Person
  change : Occurrence
structure SideEntry where
  instrument : Key
  change : Occurrence
  assent : Option (Cession.Consent Key Person)
def asDeal (d : SideEntry) : Step :=
  {act d.change with instrument:=d.instrument,consent:=d.assent}

def authorized (g : Undertaking) (c : AssignmentClause) (d : SideEntry) :=
  d.instrument==g.id && (c==AssignmentClause.withoutConsent ||
    (c==AssignmentClause.withConsent && (asDeal d).hasConsent g.parties.guarantor
      ⟨d.change.edge.stamp.day,d.change.edge.stamp.pos⟩))
theorem authorized_iff (g c d) : authorized g c d=true ↔
    d.instrument=g.id ∧ (c=.withoutConsent ∨ c=.withConsent ∧
      ∃ a, d.assent=some a ∧ a.instrument=d.instrument ∧ a.deal=d.change.id ∧
        a.guarantor=g.parties.guarantor ∧ a.fromParty=d.change.edge.origin ∧
        a.toParty=d.change.edge.next ∧
        (⟨d.change.edge.stamp.day,d.change.edge.stamp.pos⟩ : When).before a.effective=false) := by
  simp only [authorized,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,specific]
  rfl

def recorded (g : Undertaking) (t : Moment) (c : AssignmentClause) (xs : List MainEntry)
    (ys : List SideEntry) :=
  xs.all (fun x => x.right==g.secured && x.debtor==g.parties.principal) &&
    ys.all (authorized g c) && paired g t (xs.map MainEntry.change) (ys.map SideEntry.change)
theorem recorded_iff (g t c xs ys) : recorded g t c xs ys=true ↔
    (∀ x ∈ xs, x.right=g.secured ∧ x.debtor=g.parties.principal) ∧
    (∀ d ∈ ys, authorized g c d=true) ∧
    paired g t (xs.map MainEntry.change) (ys.map SideEntry.change)=true := by
  simp [recorded,List.all_eq_true,and_assoc]

theorem application :
    let x := MainEntry.mk 11 2 (ab 1)
    let d := SideEntry.mk 5 (ab 4) (some (grant 2))
    let go := recorded bank400 ⟨14,2⟩
    go .withConsent [x] [d]=true ∧ go .prohibited [x] [d]=false ∧
    go .withoutConsent [x] [{d with assent:=none}]=true ∧
    go .withConsent [x] [{d with assent:=none}]=false ∧
    go .withConsent [x] [{d with assent:=some (grant 3)}]=false ∧
    go .withConsent [x] [{d with assent:=some {grant 2 with deal:=6}}]=false ∧
    go .withConsent [x] [{d with instrument:=6}]=false ∧
    go .withConsent [{x with right:=12}] [d]=false ∧
    go .withConsent [{x with debtor:=7}] [d]=false ∧
    go .withoutConsent [x,⟨11,2,ba 2⟩] [d,⟨5,ba 5,none⟩]=true ∧
    go .withConsent [x,⟨11,2,ba 2⟩] [d,⟨5,ba 5,some (grant 2)⟩]=false := by
  repeat' first | apply And.intro | rfl
end Match

namespace End
open Obligations.IndependentGuarantee.Commencement Sent
inductive Priority where | payment | expiry | tie deriving Repr,DecidableEq
def earlierPossible (p e : Stamp) :=
  decide (p.day<e.day) || (p.day==e.day &&
    e.ordinal.all (fun n => decide (p.ordinal.getD 0<n)))
def equalPossible (p e : Stamp) :=
  p.day==e.day && p.ordinal.all (fun i => e.ordinal.all (fun j => i==j))
def combinations (p e : Stamp) :=
  [Priority.payment,.expiry,.tie].filter fun v => match v with
    | .payment => earlierPossible p e
    | .expiry => earlierPossible e p
    | .tie => equalPossible p e
def Before (p e : Stamp) (i j : Nat) := p.day<e.day ∨ (p.day=e.day ∧ i<j)
theorem earlier_iff (p e) : earlierPossible p e=true ↔
    ∃ i j, fits p i ∧ fits e j ∧ Before p e i j := by
  cases h : p.ordinal <;> cases k : e.ordinal <;>
    simp [earlierPossible,Before,fits,h,k,Option.all] <;>
    constructor
  all_goals
    first
    | (intro u; obtain ⟨i,j,u⟩ := u; omega)
    | (intro u; obtain ⟨i,u⟩ := u; omega)
    | (intro u; refine ⟨0,1,?_⟩; omega)
    | (intro u; refine ⟨0,?_⟩; omega)
    | (intro u; rename_i n; refine ⟨n+1,?_⟩; omega)
    | omega
theorem equal_iff (p e) : equalPossible p e=true ↔
    ∃ i, fits p i ∧ fits e i ∧ p.day=e.day := by
  cases h : p.ordinal <;> cases k : e.ordinal <;> simp [equalPossible,fits,h,k,Option.all]
  all_goals first | exact ⟨fun u => ⟨0,u⟩,fun ⟨_,u⟩ => u⟩ | omega

theorem realOrder (p e v) : v ∈ combinations p e ↔
    ∃ i j, fits p i ∧ fits e j ∧ (match v with
      | .payment => Before p e i j
      | .expiry => Before e p j i
      | .tie => p.day=e.day ∧ i=j) := by
  cases v <;> simp [combinations,List.mem_filter,earlier_iff,equal_iff]
  exact ⟨fun ⟨j,a,i,b,c⟩ => ⟨i,b,j,a,c⟩,fun ⟨i,a,j,b,c⟩ => ⟨j,b,i,a,c⟩⟩

theorem boundary :
    combinations (entry 21 9) (entry 21 0)=[.expiry,.tie] ∧
    combinations (entry 21 0) (entry 21 0)=[.tie] ∧
    combinations (entry 21 0) (entry 21 1)=[.payment] ∧
    combinations (entry 21 9) (entry 21 9)=[.payment,.expiry,.tie] := by
  repeat' first | apply And.intro | rfl

end End
end Dogma.Guarantee
