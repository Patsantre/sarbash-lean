import Dogma.DefenceDeliveryTests
set_option autoImplicit false
namespace Dogma.Plural.Defence.Delivery

theorem underOne {s x a c t u v} (h : both s x a c t=some (u,v)) :
    s.what.file.basis=.agreement ∧ a.p.first.basis=.agreement ∧
    a.p.first.source=s.what.file.source ∧ 0<a.p.first.units ∧
    a.p.second=s.what.file.route a.p.second.debtor s.what.holder := by
  obtain ⟨_,_,_,_,_,_,_,_,_,pr,_⟩ := (links ..).mp ((claimAndReply ..).mp h).1
  obtain ⟨_,_,_,z,_,_,_,w⟩ := (linked ..).mp pr
  obtain ⟨e,f,g,l⟩ := (sameSale ..).mp w
  exact ⟨e,f,g,l,z⟩

theorem blocked {f k a} (diff : oneSale f a=false) (p t) :
    commonGoods f k t a=false ∧ valid f p k t (.goods a)=false := by
  simp [commonGoods,valid,diff]

namespace Tests
open Defence.Trials (missing)
open Pleading.Tests (writ)

def sale (priceBasis goodsBasis : Ground) (src := 1) (units := 100) :=
  let s := writ {house with basis:=priceBasis} 11
  let a := missing 10
  let b := {a.p.first with basis:=goodsBasis,source:=src,units:=units}
  let y := {a.p.second with basis:=priceBasis}
  let d := {a with p:={a.p with first:=b,second:=y}}
  (both s ⟨54,17,closedAt,⟨s,11⟩⟩ d closedAt ⟨4,4⟩,
    owns s.what.file closedAt 11 ⟨7,17,20,.shared,.goods d⟩)

theorem origins :
    sale .agreement .agreement=(some (suspend,suspend),true) ∧
    sale .agreement .agreement 888=(none,false) ∧
    sale .agreement .injury=(none,false) ∧
    sale .agreement .injury 888=(none,false) ∧
    sale .injury .injury=(none,false) ∧
    sale .agreement .agreement 1 0=(none,false) ∧
    test [{move 28 11 0 with uid:=81},move 33 10 2]=some (⟨72,true,false⟩,⟨39,true,false⟩) ∧
    test [{move 28 11 0 with uid:=81},move 33 10 2] 10=some (⟨72,true,false⟩,⟨39,true,false⟩) := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Plural.Defence.Delivery
