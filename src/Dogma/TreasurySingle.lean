import Dogma.TreasuryCount
set_option autoImplicit false
namespace Dogma.Edict.Treasury.Public
open Record.Index (Register find)

theorem oneLoss {r a b} (h : placed r a=true) (j : placed r b=true)
    (deal : a.loss.deal=b.loss.deal) (key : a.loss.id=b.loss.id) :
    a.g=b.g ∧ a.kind=b.kind ∧ a.loss=b.loss ∧ a.victim=b.victim ∧ a.defendant=b.defendant := by
  simp only [placed,Bool.and_eq_true,beq_iff_eq] at h j
  have e := h.2
  rw [deal,key,j.2] at e
  simpa [Case.row] using (List.cons.inj e).1.symm


theorem oneSum {r a b t k k' c c' n m}
    (h : balance r a t k c=some n) (j : balance r b t k' c'=some m)
    (deal : a.loss.deal=b.loss.deal) (key : a.loss.id=b.loss.id) :
    a.victim=b.victim ∧ a.defendant=b.defendant ∧ a.loss=b.loss ∧ n=m := by
  obtain ⟨⟨p,⟨_,_,da,_⟩,_⟩,i,x,rfl⟩ := (remainder ..).mp h
  obtain ⟨⟨q,⟨_,_,db,_⟩,_⟩,l,y,rfl⟩ := (remainder ..).mp j
  obtain ⟨g,_,e,s,d⟩ := oneLoss p q deal key
  have eq : a.contract=b.contract := by rw [←da,←db,g]
  have duty : a.incident=b.incident := by simp [Case.incident,g,s]
  simp only [cash] at x y
  split at x <;> try contradiction
  split at y <;> try contradiction
  simp only [ledger,eq,duty,e] at x y
  have il := Option.some.inj (x.symm.trans y)
  exact ⟨s,d,e,by rw [il,e]⟩

theorem onePayment {r a b t k k' c c' n m}
    (h : balance r a t k c=some n) (j : balance r b t k' c'=some m)
    (x : Item Delivery) (xa : Qualifies (Redress.newDuty a.incident a.loss) x)
    (xb : Qualifies (Redress.newDuty b.incident b.loss) x) :
    a.victim=b.victim ∧ a.defendant=b.defendant ∧ a.loss=b.loss ∧ n=m := by
  have ka : x.what.forKey=a.loss.id := xa.2.1
  have kb : x.what.forKey=b.loss.id := xb.2.1
  have da : x.deal=a.loss.deal := xa.1
  have db : x.deal=b.loss.deal := xb.1
  exact oneSum h j (da.symm.trans db) (ka.symm.trans kb)

theorem shared {r a t d p c n} :
    balance r a t (.decision .applicant d p) c=some n ↔
    balance r a t (.decision .parties d p) c=some n ∧ p.applicant=a.victim := by
  simp only [remainder,Title,←path_iff,path,which]
  constructor
  · rintro ⟨⟨o,w,⟨v,f⟩,z⟩,j⟩
    exact ⟨⟨⟨o,w,v,z⟩,j⟩,f⟩
  · rintro ⟨⟨⟨o,w,v,z⟩,j⟩,f⟩
    exact ⟨⟨o,w,⟨v,f⟩,z⟩,j⟩



theorem noFuture (a : Claim) (z : Revival.Removal) (notice : Moment) (said : Bool) :
    fromClaim {a with allegesViolation:=said,caseFile:={a.caseFile with
      events:={a.caseFile.events with liftedBy:=z,notified:=notice}}} = fromClaim a := rfl

end Dogma.Edict.Treasury.Public
