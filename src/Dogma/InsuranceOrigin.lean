import Dogma.InjuryTitleInsurance
set_option autoImplicit false
namespace Dogma.Cession.Policy.Insurance
open Liability
open Dogma.One.Injury.Title (Interest)




structure Certificate where
  loss : Key
  subject : Interest
  duty : Bond
  insurance : Evidence

structure File where
  proof : Liability.File
  subject : Interest
  cert : Certificate

def tied (d : File) (f : Claim) :=
  d.proof.incident == f.loss && d.proof.whenItHappened == f.incident &&
  d.proof.against == f.right.b && d.proof.coveredBy == f.duty &&
  d.cert.loss == f.loss && d.cert.subject == d.subject && d.cert.duty == f.duty &&
  d.subject.legal == f.right.char &&
  (f.right.b.basis != .injury || f.right.b.source == f.loss) &&
  f.loss == f.covered && f.liable == f.right.b.debtor && f.victim == f.right.b.creditor &&
  f.insurer == f.duty.debtor && f.victim == f.duty.creditor &&
  f.duty.key != f.right.b.key && f.victim != f.liable &&
  f.victim != f.insurer && f.liable != f.insurer &&
  f.right.char == .ordinary && onMoney f.right.b &&
  f.duty.conduct == .doAct && f.right.b.object == f.duty.object

def Tied (d : File) (f : Claim) : Prop :=
  d.proof.incident=f.loss ∧ d.proof.whenItHappened=f.incident ∧
  d.proof.against=f.right.b ∧ d.proof.coveredBy=f.duty ∧
  d.cert.loss=f.loss ∧ d.cert.subject=d.subject ∧ d.cert.duty=f.duty ∧
  d.subject.legal=f.right.char ∧
  (f.right.b.basis=.injury → f.right.b.source=f.loss) ∧
  f.loss=f.covered ∧ f.liable=f.right.b.debtor ∧ f.victim=f.right.b.creditor ∧
  f.insurer=f.duty.debtor ∧ f.victim=f.duty.creditor ∧
  f.duty.key≠f.right.b.key ∧ f.victim≠f.liable ∧
  f.victim≠f.insurer ∧ f.liable≠f.insurer ∧
  f.right.char=.ordinary ∧ f.right.b.conduct=.doAct ∧
  (∃ c, f.right.b.object=.money c) ∧
  f.duty.conduct=.doAct ∧ f.right.b.object=f.duty.object

theorem tied_iff (d f) : tied d f=true ↔ Tied d f := by
  have M : onMoney f.right.b=true ↔
      f.right.b.conduct=.doAct ∧ ∃ c, f.right.b.object=.money c := by
    cases h : f.right.b.object <;> simp [onMoney,h]
  have B : (f.right.b.basis≠.injury ∨ f.right.b.source=f.loss) ↔
      (f.right.b.basis=.injury → f.right.b.source=f.loss) := by
    by_cases a : f.right.b.basis=.injury <;> simp [a]
  simp only [tied,Tied,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    bne_iff_ne,M,B,and_assoc]

theorem old_iff {d f} (v : Tied d f) : Connected d.proof f ↔ f.duty.basis=.agreement := by
  obtain ⟨a,b,c,l,_,_,_,_,e,m,r⟩ := v
  exact ⟨fun h => h.2.2.2.2.2.2.1,fun j => ⟨a,b,c,l,e,m,j,r⟩⟩

theorem another_debt {d f x} (v : Tied d f) (q : Liability.Received f x) :
    Qualifies f.duty x.receipt ∧ ¬ Qualifies f.right.b x.receipt := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,_⟩ := v
  exact ⟨q.2.1,fun m => h (q.2.1.2.1.symm.trans m.2.1)⟩




theorem amount {d f x t} (v : Tied d f) (q : Liability.Received f x)
    (k : x.known.through t=true) (yes n y) :
    record f yes n x=y ↔ Entry f t yes n x y := by
  let g := {f with duty:={f.duty with basis:=.agreement}}
  let a := {d.proof with coveredBy:=g.duty}
  have l : Connected a g := by
    obtain ⟨u,w,c,_,_,_,_,_,e,m,r⟩ := v
    exact ⟨u,w,c,rfl,e,m,rfl,r⟩
  exact line l q k yes n y

theorem course {d f t} (c : Tied d f) (yes n xs ys)
    (good : ∀ x ∈ xs, Liability.Received f x ∧ x.known.through t=true) :
    ledger f yes n xs=ys ↔ Course f t yes n xs ys := by
  induction xs generalizing n ys with
  | nil => exact ⟨by rintro rfl; exact .nil,by intro h; cases h;rfl⟩
  | cons x xs ih =>
    obtain ⟨w,v⟩ := good x (by simp)
    have sub : ∀ a ∈ xs, Liability.Received f a ∧ a.known.through t=true :=
      fun a m => good a (List.mem_cons_of_mem _ m)
    have e : n-moved (record f yes n x)=rest yes n x.receipt.what.units := by
      rw [moved_eq]; cases yes <;> simp [rest] <;> omega
    constructor
    · rintro rfl
      rw [ledger]
      refine .cons ((amount c w v ..).mp rfl) ?_
      rw [e]; exact (ih _ _ sub).mp rfl
    · intro h
      cases h with
      | cons j k =>
        rw [←(amount c w v ..).mpr j] at k ⊢
        rw [e] at k
        rw [ledger,(ih _ _ sub).mpr k]

end Dogma.Cession.Policy.Insurance
