import Dogma.AssumedWarrantyViews
import Dogma.AssumedSuretyFunds
import Dogma.AssumedBundle
import Dogma.AssumedSales
import Dogma.AssumedPair
set_option autoImplicit false
namespace Dogma.Assumption.Roll
open Protection
open Defence (Time)

theorem independent (r x a) (h : Independent.answer r x=some a) :
    AtDate x.record (Cession.Archive.clock (Independent.cut x)) := by
  obtain ⟨t,b,⟨_,_,u,_⟩,_⟩ := (Independent.review ..).mp h
  exact ((Backup.entered ..).mp u).1

theorem first (x : Backup.File) (q : Backup.Point) (ok : Backup.Valid x q) :
    AtDate x.record (Backup.whenAt x) := by
  obtain ⟨_,_,_,u,_⟩ := ok
  exact ((Backup.entered ..).mp u).1

theorem surety (c a) (h : Backup.Funding.assess c=some a) :
    AtDate c.file.record (Backup.whenAt c.file) := by
  obtain ⟨b,ls,⟨_,j,_⟩,_⟩ := (Backup.Funding.audit ..).mp h
  obtain ⟨q,_,g,_⟩ := (Backup.title_iff ..).mp j
  exact first _ q g

theorem pledge (v x a) (h : Backup.pledge v x=some a) :
    AtDate x.record (Backup.whenAt x) := by
  obtain ⟨q,g,_⟩ := (Backup.reviewed ..).mp h
  exact first _ q g

theorem sale (f r p c s k b v)
    (h : Defence.Price.inspect f r p c s k b=.ok v) : AtDate f c :=
  ((get ..).mp h).1

theorem bundle (x : ScopeOfRight.Packet) (conflict : ¬AtDate x.file x.cut) :
    ScopeOfRight.read x=ScopeOfRight.declined := by
  simp [ScopeOfRight.read,names,conflict]

theorem pair (f a b c s z) (u : Defence.Pair.status f a b c s=some z) : AtDate f c := by
  obtain ⟨_,_,_,j,_⟩ := (Defence.Pair.confirmed ..).mp u
  exact j

end Dogma.Assumption.Roll
