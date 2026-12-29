import Dogma.UnderlyingSite
import Dogma.Quality
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 17000
namespace Dogma.Backing.UnderlyingGround.OnSite
open Main

theorem credited {r} (ok : effect r = .performed) :
    let f := (posted r).file
    Received f.bond f.cut f.events f.bond.units ∧
    Standard.Allowed r.reading r.rules r.offer.place ∧ r.offer.received = true := by
  obtain ⟨⟨_,_,_,party,units,_,cut⟩,exactly,got⟩ := (performed r).mp ok
  refine ⟨(received_iff ..).mp ?_,exactly.2.2.2,got⟩
  change volume r.matter.file.bond r.matter.file.cut [r.offer.act] = r.matter.file.bond.units
  simp [volume,cut,(direct_iff ..).mpr party,units.symm]



theorem closed {r y rows p a} (h : effect r = .performed)
    (u : run r y = some rows) (m : (p,a) ∈ rows) (k : Stage) : p.request k = none := by
  have eq : rows = inspect (posted r) y := by
    simpa [run,book,h] using u.symm
  subst rows
  obtain ⟨ind,fromRecord,_⟩ := (UnderlyingGround.row_iff ..).mp m
  have whole : p.assessed = (posted r).file.bond.units := by
    have g : (posted r).scope = .full := ((performed ..).mp h).1.2.1
    have v := ind.2.2.2
    rw [g] at v
    exact v
  cases e : p.request k with
  | none => rfl
  | some b =>
    have o : (assess (posted r) p.sound p.assessed).request k = some b := by
      rw [fromRecord,e]
    obtain ⟨_,_,_,_,q,recv,lt,_⟩ := (request_iff ..).mp o
    have same := ((received_iff ..).mpr recv).symm.trans ((received_iff ..).mpr (credited h).1)
    exact False.elim (Nat.ne_of_lt lt (same.trans whole.symm))

theorem legal_iff (r y n k b) :
    (∃ rows p, run r y = some rows ∧ (p,some false) ∈ rows ∧
      p.assessed = n ∧ p.request k = some b) ↔
    effect r = .offered ∧ Independent r.matter true n ∧ Linked r.matter.file y ∧
    y.paper.effective = false ∧ Founded r.matter.file r.matter.cause ∧
    Allowed r.matter.file r.matter.restrictions k ∧ Timely r.matter.file k ∧
    0 < n ∧ b = {r.matter.file.bond with units := n} := by
  constructor
  · rintro ⟨rows,p,h,m,num,ask⟩
    have e : effect r = .offered := by
      cases f : effect r with
      | offered => rfl
      | performed => rw [closed f h m k] at ask; cases ask
      | _ => simp [run,book,f] at h
    have eq : rows = inspect r.matter y := by simpa [run,book,e] using h.symm
    subst rows
    obtain ⟨i,a,c,f,u,t,q,w,l,rfl⟩ := (survives_iff ..).mp ⟨p,m,num,ask⟩
    have empty := ((offered ..).mp e).1.1
    have zero := (received_iff ..).mpr w
    simp [empty,volume] at zero
    subst q
    exact ⟨e,i,a,c,f,u,t,l,by simp⟩
  · rintro ⟨e,i,a,c,f,u,t,pos,rfl⟩
    have empty := ((offered ..).mp e).1.1
    obtain ⟨p,m,num,ask⟩ := (survives_iff r.matter y n k {r.matter.file.bond with units := n}).mpr
      ⟨i,a,c,f,u,t,0,(received_iff ..).mp (by simp [empty,volume]),pos,by simp⟩
    exact ⟨_,p,by simp [run,book,e],m,num,ask⟩

end Dogma.Backing.UnderlyingGround.OnSite
