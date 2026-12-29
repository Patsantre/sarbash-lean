import Dogma.DeviationSeriesAnswer
import Dogma.DeviationPriceTests
set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 11000000
namespace Dogma.Exchange.DeviationPrice.Series.Tests
open DeviationBasis
open DeviationPrice.Tests (order base harm note paid delivered cured strict free file
  shortage liftSale losses cap35)

def liftBuyer : Source × Clause := (.contract,.court .buyer .lift)
def enforceBuyer : Source × Clause := (.statute,.court .buyer .retain)
def replyAt (h : Story) (x : Harm) (p : Nat) (cs : List (Source × Clause) := []) :=
  (review (file h cs) h x note p 1).map fun a =>
    a.2.map fun z => (z.left,z.link,z.suspension,z.abandonment,z.price,z.supply)

theorem shortage40 :
    position (file shortage) shortage strict .abandon=none ∧
    DeviationBasis.hearing (file shortage) shortage strict (goods shortage 1)=none ∧
    replyAt shortage harm 40 =
      [some (8,some true,some (.fixed 60),some (.fixed 60),some .pass,some .insufficient)] ∧
    replyAt shortage harm 41 =
      [some (8,some true,some (.fixed 60),some (.fixed 60),some .suspension,some .insufficient)] := by
  repeat' first | apply And.intro | rfl

theorem side :
    replyAt shortage harm 40 [liftSale]=replyAt shortage harm 40 ∧
    replyAt shortage harm 40 [liftBuyer]=
      [some (8,some true,some (.fixed 60),some (.fixed 60),some .pass,some .pass)] ∧
    (review (file shortage [liftBuyer,enforceBuyer] [strict,free]) shortage harm note 40 1).map
      (fun r => (r.1,r.2.bind Answer.supply))=
      [(strict,some .insufficient),(free,some .pass)] ∧
    limit (file shortage [cap35]) shortage strict harm .suspend=some (.fixed 35) ∧
    limit (file shortage [cap35]) shortage strict harm .abandon=some (.fixed 60) := by
  repeat' first | apply And.intro | rfl

def price17 : Item Delivery := ⟨34,7,⟨6,6⟩,⟨8,1,0,.money 1,17⟩⟩
def more := {paid 2 with uid:=35,time:=⟨6,5⟩}
def one := {cured with xs:=cured.xs++[price17],cut:=⟨6,7⟩}
def split (a : Item Delivery) := {one with xs:=[paid 2,delivered 100,a,price17]}
def twice := split more
def last := {harm with settledAt:=⟨6,5⟩}
def money (h : Story) (x : Harm) (p : Nat) :=
  (review (file h) h x note p 1).map fun a =>
    a.2.map fun z => (z.left,z.link,z.price)

theorem amounts :
    losses twice 83=[(strict,.response (some .reserved) none none,none)] ∧
    money one harm 83=[some (8,some true,some .pass)] ∧
    money twice last 83=money one harm 83 ∧
    money twice last 84=[some (8,some true,some .amount)] ∧
    money twice harm 83=[none] ∧
    money twice {last with received:=2} 83=[none] ∧
    money twice {last with settledAt:=⟨6,6⟩} 83=[none] := by
  repeat' first | apply And.intro | rfl

theorem documents :
    money (split {more with uid:=32}) last 83=[none] ∧
    money (split {more with uid:=31}) last 83=[none] ∧
    money (split {more with time:=⟨6,4⟩}) last 83=[none] ∧
    money (split {more with what:={more.what with recipient:=2}}) last 83=[none] ∧
    money (split {more with what:={more.what with forKey:=8}}) last 83=[none] ∧
    review (file one) twice last note 83 1=[] ∧
    review (file (saleRows twice last)) twice last note 83 1=[] := by
  repeat' first | apply And.intro | rfl

end Dogma.Exchange.DeviationPrice.Series.Tests
