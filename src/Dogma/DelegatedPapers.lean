import Dogma.AuthorityTime
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Dogma.Offset.Delegated
open Actor Foreign

theorem unchanged (v d a s t) (ok : authority v d a .sent s t=true)
    (less : t.frame.proposal.what.units<t.frame.principal.units) :
    scenario d a .sent s t=t ∧ must v.parties t=true ∧ documented d t=true := by
  obtain ⟨rfl,q,_,p⟩ := actual _ _ _ _ _ _ ok less
  have tm := ((authorized_iff ..).mp ok).2.2.2.2.1
  have eq : scenario d a .sent .part t=t := by
    simp [scenario,←tm,←q]
  have doc := ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp ok).1).2
  rw [eq] at p doc
  exact ⟨eq,p,doc⟩

theorem partialSent (v d s cut t z) (ok : account v d .sent s cut=some z)
    (file : d.delegated=some t)
    (less : t.frame.proposal.what.units<t.frame.principal.units) :
    s=.part ∧ z.net=t.frame.proposal.what.units ∧ z.cash=0 ∧
      must v.parties t=true ∧ EventKeys.Unique (paperKeys d t) := by
  obtain ⟨⟨_,_,_,a,y,_,k,_,_,_,safe⟩,_,rfl⟩ := (fullBalance ..).mp ok
  cases Option.some.inj (k.symm.trans file)
  have h := (authorized_iff ..).mpr safe
  obtain ⟨size,amount_,_,_⟩ := actual _ _ _ _ _ _ h less
  obtain ⟨_,accept,papers⟩ := unchanged _ _ _ _ _ h less
  exact ⟨size,amount_.symm,rfl,accept,(documented_iff ..).mp papers⟩

def put (t : Tender) (xs : List (Item Order)) := {t with frame:={t.frame with directions:=xs}}
def changeId (t : Tender) (k : Key) :=
  {t with frame:={t.frame with proposal:={t.frame.proposal with uid:=k}}}
def paper := instruction true false

theorem repeated :
    let t := offer true 60 8 60
    let y := some (Bal.mk 40 0 0 60)
    let bad := put (grant true) [paper,paper]
    proposed t=y ∧ proposed (put t [paper,paper])=none ∧
    documented (presenting t) (put t [paper,{paper with uid:=7}])=true ∧
    (put t [paper,{paper with uid:=7}]).frame.assigned=false ∧
    proposed (put t [paper,{paper with uid:=7}])=none ∧
    proposed (put t [paper,{paper with uid:=7,time:=⟨4,3⟩}])=y ∧
    proposed (put t [{paper with uid:=7,time:=⟨4,3⟩},paper])=none ∧
    proposed (put t [paper,{paper with uid:=17}])=none ∧
    proposed (put t [{paper with uid:=8}])=none ∧
    proposed (changeId t 6)=none ∧ proposed (changeId t 17)=none ∧
    proposed (changeId t 18)=y ∧
    openClaims (presenting bad) {}=none ∧
    openClaims (presenting (changeId (grant true) 17)) {}=none ∧
    openClaims (presenting (grant true)) {}=y ∧
    account {} (presenting bad) .sent .whole endAt=none ∧
    account {} (presenting bad) .served .whole endAt=none := by
  intro t y bad; repeat' first | apply And.intro | rfl

theorem later :
    let t := grant true
    let d := fun s => presenting (put t [paper,{paper with time:=s}])
    let y := some (Bal.mk 40 0 0 60)
    account {} (d ⟨8,1⟩) .sent .whole endAt=none ∧
    account {} (d ⟨8,2⟩) .sent .whole endAt=y ∧
    account {} (d ⟨8,2⟩) .served .whole endAt=none ∧
    account {} (d ⟨10,1⟩) .served .whole endAt=none ∧
    account {} (d ⟨10,2⟩) .served .whole endAt=y := by
  intro t d y; repeat' first | apply And.intro | rfl
end Dogma.Offset.Delegated
