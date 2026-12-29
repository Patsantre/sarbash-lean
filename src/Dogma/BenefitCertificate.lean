import Dogma.NeighbourBalance



set_option autoImplicit false
namespace Dogma.Replacement.Benefit

structure Statement where
  right : View
  detail : Option Portion
  deriving Repr, DecidableEq

def certificate (m : Meaning) (v : Reading) (f : Facts) (l : Limits) (x : Attributes) :=
  (linked m v f).map (fun u => Statement.mk u (issue v f l x))

def extract (m v f l x) := (certificate m v f l x).bind Statement.detail

theorem produced (m v f l x p) :
    extract m v f l x=some p ↔ Compatible m f ∧ issue v f l x=some p := by
  cases h : agrees m f <;> simp [extract,certificate,linked,←agrees_iff,h]

theorem authorized (m v f l x p) :
    extract m v f l x=some p ↔ ∃ n, linked m v f=some (.entitled n) ∧
      Follows l f.bond n ∧ x.due=f.t.due ∧ separate f.bond x=true ∧ Content f l x n p := by
  cases h : agrees m f <;> simp [produced,linked,←agrees_iff,h,issue_iff]

theorem extent (m v f l x p) (d : extract m v f l x=some p) :
    p.remaining+p.acquired.units ≤ f.bond.units ∧ p.acquired.debtor=f.bond.debtor ∧
    p.acquired.creditor=f.person ∧ p.acquired.key=f.bond.key ∧ p.terms.due=f.t.due := by
  have h := ((produced ..).mp d).2
  obtain ⟨u,t,a,b,_⟩ := no_double h
  exact ⟨u,t,a,b,originalDue _ _ _ _ _ h⟩

def alternativesAt (m v f l x) :=
  (possible m v f).map (fun k =>
    (k.1, Statement.mk k.2 (issue v {f with otherCompensation:=k.1} l x)))

theorem allPossibilities (m v f l x b a) :
    (b,a) ∈ alternativesAt m v f l x ↔
    let g := {f with otherCompensation:=b}
    b ≤ f.paid ∧ Coherent g ∧ certificate m v g l x=some a := by
  simp only [alternativesAt,List.mem_map]
  constructor
  · rintro ⟨⟨k,s⟩,yes,h⟩
    obtain ⟨le,c,u,rfl⟩ := (possible_iff ..).mp yes
    cases h
    exact ⟨le,c,by simp [certificate,linked,(agrees_iff ..).mpr u]⟩
  · rintro ⟨le,c,r⟩
    let g := {f with otherCompensation:=b}
    by_cases h : agrees m g=true
    · simp [certificate,linked,show agrees m {f with otherCompensation:=b}=true from h] at r
      exact ⟨(b,solution v g),(possible_iff ..).mpr ⟨le,c,(agrees_iff ..).mp h,rfl⟩,congrArg (Prod.mk b) r⟩
    · simp [certificate,linked,show agrees m {f with otherCompensation:=b}≠true from h] at r

def partialHelp (e : Evidence) : Facts :=
  {help e 0 with t:={Foreign.garden false false e with frame:=(initiativePayment 40).t.frame}}
def terms := {details with due:=⟨9,9⟩}
def parties (m v f) :=
  (extract m v f {} terms).map fun p =>
    (p.predecessor,p.remaining,p.acquired.creditor,p.acquired.debtor,p.acquired.units)

theorem contradiction (v : Reading) (m : Meaning) (l x) :
    certificate m v (partialHelp .conflict) l x=none ∧
    extract m v (partialHelp .conflict) l x=none := by
  cases m <;> exact ⟨rfl,rfl⟩

theorem shares :
    parties .someValue .explanation (partialHelp .yes)=none ∧
    parties .someValue .quotation (partialHelp .yes)=none ∧
    parties .someValue .quotation (partialHelp .no)=some (20,60,30,10,40) ∧
    parties .someValue .explanation (partialHelp .no)=some (20,60,30,10,40) ∧
    parties .someValue .explanation (partialHelp .unknown)=some (20,60,30,10,40) ∧
    parties .someValue .splitAmount (help .yes 40)=some (20,0,30,10,60) ∧
    parties .someValue .splitAmount (help .no 40)=none ∧
    parties .equivalent .splitAmount (help .no 40)=some (20,0,30,10,60) ∧
    extract .someValue .explanation (partialHelp .no) {} details=none ∧
    certificate .someValue .explanation (help .yes 40) {} terms=some ⟨.notDetermined,none⟩ ∧
    certificate .someValue .explanation (help .yes 100) {} terms=some ⟨.noTransfer,none⟩ := by
  repeat' first | apply And.intro | rfl
end Dogma.Replacement.Benefit
