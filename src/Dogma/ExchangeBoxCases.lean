import Dogma.ExchangeObject
import Dogma.ExchangeCases
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Dogma.Cession.Exchange.Box

theorem noPromise (x t ds s p n q)
    (h : benefit x t ds none s=some (.actual p n q)) : q=0 := by
  have e := ((different ..).mp h).1
  obtain ⟨_,_,_,a,_,w⟩ := (Warranty.sale_iff ..).mp e
  unfold Warranty.secure at w
  split at w
  · contradiction
  exact (Option.some.inj w).symm

theorem guarantee (x t ds s p n c q) (g : 0<q)
    (h : benefit x t ds (some c) s=some (.actual p n q)) :
    q≤c.cap ∧ q≤n ∧ s.acquired.terms.due.day<t.day := by
  obtain ⟨k,l,m⟩ := (different ..).mp h
  obtain ⟨_,_,ud,a,b⟩ := Warranty.protectedAmount _ _ _ _ _ _ _ _ _ _ _ k g
  have e := (received_iff ..).mpr l
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,s1,_⟩,_⟩ := (Warranty.sale_iff ..).mp k
  have f : s.acquired.b.units = min x.right.b.units x.consent.quantity := by rw [s1]; rfl
  exact ⟨a,by omega,ud⟩

namespace Tests
open Exchange.Trials

def shape (o : Object) : Defects.Case :=
  let g := Actor.forDebtor o 10 6 1
  ⟨g,true,true,false,false,⟨8,1⟩,⟨9,1⟩⟩

theorem distinction :
    Defects.quality .context (shape (.thing 6))=some 10 ∧
    Defects.quality .context (shape (.right 6))=none ∧
    Defects.quality .literal (shape (.right 6))=none ∧
    Defects.quality .context {shape (.thing 6) with defect:=false}=none ∧
    Defects.quality .context {shape (.thing 6) with delivered:=false}=none := by
  repeat' first | apply And.intro | rfl

def single := f (.sale 1 1 ⟨7,1⟩) 1
def sent : Item Delivery := ⟨91,17,⟨20,2⟩,⟨7,2,6,.money 1,1⟩⟩
def applyTo (u : Review) (t := Moment.mk 21 2) (seen := t) (ps : Entries := [payIn 1])
    (ds : Entries := []) (c : Option Warranty.Cover := none) :=
  examine single u .list t seen ps ds [] c

theorem evidence :
    applyTo clear=some (.actual 0 1 0) ∧
    applyTo defect=some (.defective (.due 1 0)) ∧
    applyTo {defect with ground:=87}=some (.defective (.due 1 0)) ∧
    applyTo {defect with ground:=187}=some (.defective (.due 1 0)) ∧
    applyTo {defect with failure:=.unknown}=some .notKnown ∧
    applyTo {defect with failure:=.conflict}=some .conflict ∧
    applyTo defect ⟨4,1⟩ ⟨25,1⟩ []=none ∧
    applyTo defect ⟨5,0⟩ ⟨25,1⟩ []=none ∧
    applyTo defect ⟨5,1⟩ ⟨8,1⟩ []=some .notKnown ∧
    applyTo defect ⟨5,1⟩ ⟨8,2⟩ []=some (.defective (.due 0 0)) ∧
    applyTo defect ⟨21,2⟩ ⟨21,2⟩ [{payIn 1 with uid:=11}]=none := by
  repeat' first | apply And.intro | rfl

def collectAt (ds : Entries := []) (c : Option Warranty.Cover := none) (d := 21) (u := clear) :=
  applyTo u ⟨d,3⟩ ⟨d,3⟩ [payIn 1] ds c

def promise := Warranty.Trials.receipt 1

theorem collection :
    collectAt [] (some promise) 20=some (.actual 0 1 0) ∧
    collectAt [] (some promise)=some (.actual 0 1 1) ∧
    collectAt [sent] (some promise)=some (.actual 1 0 0) ∧
    collectAt [sent]=some (.actual 1 0 0) ∧
    collectAt [{sent with uid:=71}]=none ∧
    collectAt [{sent with what:={sent.what with recipient:=3}}]=none ∧
    collectAt [sent] (some {promise with surety:=8})=none ∧
    collectAt [sent] none 21 defect=none := by
  repeat' first | apply And.intro | rfl

end Tests
end Dogma.Cession.Exchange.Box
