import Dogma.InnerGiftFacts
import Dogma.CompetitionFile





set_option autoImplicit false
namespace Dogma.InnerGift
open Replacement



def statement (v : Reading) (f : Facts) (l : Limits) (x : Attributes) : Benefit.Statement :=
  ⟨solution v (surface f), issue v (surface f) l x⟩

theorem sameBenefit (m f) : Benefit.agrees m (surface f) = Benefit.agrees m f := by
  have h : Benefit.expects m (surface f) = Benefit.expects m f := by
    cases m <;> simp only [Benefit.expects,coverage] <;> rfl
  unfold Benefit.agrees
  rw [h]
  rfl

theorem certificate (m v f l x) (a : Benefit.Compatible m f) :
    Benefit.certificate m v (surface f) l x=some (statement v f l x) := by
  simp [Benefit.certificate, Benefit.linked, sameBenefit,(Benefit.agrees_iff ..).mpr a, statement]

theorem oldAnswers (v f l x) (h : Coherent f) :
    statement v f l x = ⟨solution v f,issue v f l x⟩ := by
  have u : solution v (surface f)=solution v f := by
    simp only [solution,(consistent_iff _).mpr ((rejoin f).mp h).2,
      (consistent_iff _).mpr h,coverage]
    rfl
  unfold statement issue
  rw [u]
  rfl



def NoClaim (f : Facts) := f.gift ≠ none ∨ covered f=f.paid
def Interest (f : Facts) := f.gift=none ∧ Voluntary f ∧ covered f=0

def Author (f : Facts) (a : View) :=
  (NoClaim f ∧ a=.noTransfer) ∨
  (Interest f ∧ a=.entitled f.paid) ∨
  (¬ NoClaim f ∧ ¬ Interest f ∧ a=.notDetermined)

theorem separateCases (f) (h : Clear f) (a : NoClaim f) : ¬ Interest f := by
  rintro ⟨w,_,z⟩
  rcases a with b|b
  · exact b w
  have p := (paid_bounds f h.1).1
  omega

theorem literal (f) (h : Clear f) :
    solution .quotation (surface f)=.entitled f.paid :=
  (primary ..).mpr ⟨h.2.2.2,h.1,.inl ⟨rfl,rfl⟩⟩

theorem author_iff (f a) (h : Clear f) :
    solution .explanation (surface f)=a ↔ Author f a := by
  by_cases n : NoClaim f
  · have no : (surface f).gift≠none ∨ covered (surface f)=(surface f).paid := by
      rw [coverage]
      exact n
    rw [no_second _ _ h.2.2.2 h.1 (by decide) no]
    simp [Author,n,separateCases f h n,eq_comm]
  have g : f.gift=none := by
    cases x : f.gift with
    | none => rfl
    | some _ => exact False.elim (n (.inl (by simp [x])))
  have ne : covered f≠f.paid := fun z => n (.inr z)
  have v : initiative f=true ↔ Voluntary f := by
    simp [initiative,Voluntary,← Actor.assigned_iff]
  have yes : Foreign.taken (surface f).t (surface f).received=true :=
    (Foreign.receipt_iff ..).mpr h.1
  have k : (surface f).gift=none := g
  have r : (surface f).paid=f.paid := rfl
  have i : initiative (surface f)=initiative f := rfl
  simp only [solution,(consistent_iff _).mpr h.2.2.2,yes,k,r,i,coverage]
  have pos := Nat.ne_of_lt (paid_bounds f h.1).1
  cases u : initiative f <;> by_cases z : covered f=0 <;>
    simp [Author,n,Interest,g,← v,u,ne,z,pos,eq_comm (a:=a)]



def PortionOf (f : Facts) (l : Limits) (x : Attributes) (p : Portion) :=
  Follows l f.bond f.paid ∧ x.due=f.t.due ∧ separate f.bond x=true ∧
    Content f l x f.paid p

theorem quoteIssue (f l x p) (h : Clear f) :
    (statement .quotation f l x).detail=some p ↔ PortionOf f l x p := by
  simp only [statement, issue_iff, literal f h, View.entitled.injEq]
  constructor
  · rintro ⟨_,rfl,w⟩
    exact w
  exact fun w => ⟨_,rfl,w⟩

theorem authorClaim (f n) (h : Clear f) :
    solution .explanation (surface f)=.entitled n ↔ Interest f ∧ n=f.paid := by
  rw [author_iff f _ h]
  simp [Author]

theorem authorIssue (f l x p) (h : Clear f) :
    (statement .explanation f l x).detail=some p ↔ Interest f ∧ PortionOf f l x p := by
  simp only [statement,issue_iff,authorClaim f _ h]
  constructor
  · rintro ⟨n,⟨a,rfl⟩,b⟩
    exact ⟨a,b⟩
  exact fun ⟨a,b⟩ => ⟨_,⟨a,rfl⟩,b⟩

theorem noSecond (f l x) (h : Clear f) (n : NoClaim f) :
    statement .explanation f l x = ⟨.noTransfer,none⟩ := by
  have a := (author_iff f _ h).mpr (.inl ⟨n,rfl⟩)
  simp [statement,issue,a]

theorem bounds (f l x p) (h : Clear f) (u : PortionOf f l x p) :
    p.predecessor=f.bond.creditor ∧ p.acquired.debtor=f.bond.debtor ∧
    p.acquired.creditor=f.person ∧ address p.acquired=address f.bond ∧
    p.acquired.source=f.bond.source ∧ p.terms.due=f.t.due ∧
    0<p.acquired.units ∧ p.acquired.units=f.paid ∧
    p.remaining+p.acquired.units=f.bond.units := by
  obtain ⟨_,d,_,b,s,t,w,_⟩ := u
  rw [t]
  exact ⟨b,rfl,rfl,rfl,rfl,w.trans d,(paid_bounds _ h.1).1,rfl,s⟩



def Basis (f : Facts) (l : Limits) (x : Attributes) (p : Portion) :=
  ∃ s, Cession.Change (Cession.Third.title f l x)
    (Cession.Third.file f f.act.uid) f.act.time true s ∧ Cession.Third.project s=p

theorem sameTransfer (f l x) :
    (statement .quotation f l x).detail =
      Cession.Third.transfer (surface f) l x f.act.uid :=
  (Cession.Third.common ..).symm

theorem byLaw (f l x p) (h : Clear f) :
    (statement .quotation f l x).detail=some p ↔
      Follows l f.bond f.paid ∧ x.due=f.t.due ∧ separate f.bond x=true ∧ Basis f l x p := by
  have ready : Cession.Third.withinScope (surface f) l x=true ↔
      Follows l f.bond f.paid ∧ x.due=f.t.due ∧ separate f.bond x=true := by
    have limit := ((Cession.Third.performed (surface f) l x f.act.uid).mpr h.1).2
    simp only [Cession.Third.withinScope, Bool.and_eq_true, limit,
      (consistent_iff _).mpr h.2.2.2,true_and,beq_iff_eq,admissible_iff,paid f h.1,and_assoc]
    exact Iff.rfl
  have enabled (r : Cession.Third.withinScope (surface f) l x=true) :
      (statement .quotation f l x).detail=some p ↔ Basis f l x p := by
    rw [sameTransfer,Cession.Third.transfer,r,Option.map_eq_some']
    simp only [Basis,← Cession.change_iff]
    exact Iff.rfl
  constructor
  · intro d
    obtain ⟨a,b,c,_⟩ := (quoteIssue _ _ _ _ h).mp d
    exact ⟨a,b,c,(enabled (ready.mpr ⟨a,b,c⟩)).mp d⟩
  rintro ⟨a,b,c,d⟩
  exact (enabled (ready.mpr ⟨a,b,c⟩)).mpr d

theorem origin (f l x p) (h : Basis f l x p) :
    ∃ s, s.source=f.act.uid ∧ s.atDate=f.act.time ∧ Cession.Third.project s=p ∧
      Cession.Trigger (Cession.Third.title f l x) (Cession.Third.move f f.act.uid)
        (Cession.Third.cause f f.act.uid) := by
  obtain ⟨s,g,r⟩ := h
  obtain ⟨_,_,_,_,_,t,_,_,e⟩ := g
  exact ⟨s,e.2.2.1,e.2.2.2,r,t⟩


theorem inventory (m f l x i p) (a : Benefit.Compatible m f) :
    Competition.Attach.audit .quotation (surface f) l x i=some p ↔
      Competition.Attach.ready f l x i=true ∧
      (statement .quotation f l x).detail=some p ∧
      Competition.Attach.checkedRefs p.terms (Competition.Attach.acquired f i)=true := by
  have g : Benefit.Compatible m (surface f) :=
    (Benefit.agrees_iff ..).mp ((sameBenefit m f).trans ((Benefit.agrees_iff ..).mpr a))
  have e : Benefit.Compatible .someValue (surface f) ∨ Benefit.Compatible .equivalent (surface f) := by
    cases m
    · exact .inl g
    · exact .inr g
  rw [Competition.Attach.sameTransfer _ _ _ _ _ f.act.uid,and_iff_right e,sameTransfer]
  exact Iff.rfl

def Quoted (f : Facts) (l : Limits) (x : Attributes) (s : Benefit.Statement) :=
  s.right=.entitled f.paid ∧ ∀ p, s.detail=some p ↔ PortionOf f l x p

def Explained (f : Facts) (l : Limits) (x : Attributes) (s : Benefit.Statement) :=
  Author f s.right ∧ ∀ p, s.detail=some p ↔ Interest f ∧ PortionOf f l x p

theorem sameOption {α : Type} {a b : Option α} (h : ∀ p, a=some p ↔ b=some p) : a=b := by
  cases a with
  | some p => exact ((h p).mp rfl).symm
  | none =>
    cases b with
    | none => rfl
    | some p => exact (h p).mpr rfl

theorem sameStatement {a b : Benefit.Statement} (v : a.right=b.right)
    (d : a.detail=b.detail) : a=b := by
  cases a; cases b; simp_all

theorem quoted_iff (f l x s) (h : Clear f) :
    statement .quotation f l x=s ↔ Quoted f l x s := by
  constructor
  · rintro rfl
    exact ⟨literal f h,fun p => quoteIssue f l x p h⟩
  rintro ⟨a,b⟩
  have d := sameOption (fun p => (quoteIssue f l x p h).trans (b p).symm)
  exact sameStatement ((literal f h).trans a.symm) d

theorem explained_iff (f l x s) (h : Clear f) :
    statement .explanation f l x=s ↔ Explained f l x s := by
  constructor
  · rintro rfl
    exact ⟨(author_iff _ _ h).mp rfl,fun p => authorIssue f l x p h⟩
  rintro ⟨a,b⟩
  have d := sameOption (fun p => (authorIssue f l x p h).trans (b p).symm)
  exact sameStatement ((author_iff _ _ h).mpr a) d

theorem fullCover (f d) (h : Clear f) (o : f.own=some d) (a : d.amount=f.paid) :
    covered f=f.paid ∧ f.gift=none := by
  have le := coverBound _ h
  have n : f.gift=none := by
    cases w : f.gift with
    | none => rfl
    | some g =>
      have r := (giftOnly f g h w).2.2.1
      rw [o] at r
      contradiction
  refine ⟨?_,n⟩
  simp only [covered,o,Option.map,Option.getD,a] at le ⊢
  omega



theorem equalDebts (f d l x) (h : Clear f) (o : f.own=some d)
    (a : d.amount=f.paid) (u : f.bond.units=f.paid) (b : d.against.units=f.paid) :
    internalBalance f=some (0,0) ∧ f.bond.answer.against≠f.person ∧
    d.against.debtor=f.person ∧ d.against.creditor=f.bond.debtor ∧ f.gift=none ∧
    (statement .quotation f l x).right=.entitled f.paid ∧
    statement .explanation f l x=⟨.noTransfer,none⟩ := by
  obtain ⟨k,g⟩ := fullCover _ _ h o a
  obtain ⟨_,_,v,w,_⟩ := h.2.2.1 d o
  exact ⟨(pair_iff ..).mpr ⟨h,d,o,by omega,by omega⟩,Ne.symm h.1.1.1,v,w,g,
    literal _ h,noSecond _ _ _ h (.inr k)⟩


theorem release (f w l x) (g : fulfills f w=true) :
    f.own=none ∧ internalBalance f=none ∧
    f.bond.units-f.paid+w.payment.what.units=f.bond.units ∧
    (statement .quotation f l x).right=.entitled w.payment.what.units ∧
    statement .explanation f l x=⟨.noTransfer,none⟩ := by
  obtain ⟨b,_,_,n,_⟩ := (gift_iff ..).mp g
  obtain ⟨q,_,a,_,r,_⟩ := giftAmount f w g
  have h := (clear_iff _).mp ((Bool.and_eq_true ..).mp g).2
  rw [← a]
  exact ⟨n,q,r,literal f h,noSecond _ _ _ h (.inl (by simp [b.2.2.2.2]))⟩

theorem partlyCovered (f l x) (h : Clear f) (small : 0<covered f)
    (less : covered f<f.paid) :
    (statement .quotation f l x).right=.entitled f.paid ∧
    statement .explanation f l x=⟨.notDetermined,none⟩ := by
  have n : ¬NoClaim f := by
    rintro (g|e)
    · cases w : f.gift with
      | none => contradiction
      | some a =>
        have z := (giftOnly f a h w).2.1
        omega
    · omega
  have i : ¬Interest f := fun a => (Nat.ne_of_gt small) a.2.2
  have k := (author_iff f _ h).mpr (.inr (.inr ⟨n,i,rfl⟩))
  exact ⟨literal _ h, by simp [statement,issue,k]⟩

end Dogma.InnerGift
