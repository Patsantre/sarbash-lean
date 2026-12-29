import Dogma.ThirdOffset


set_option autoImplicit false
namespace Dogma.Offset.ForeignClose

theorem integrity (v d t) (ok : Authorized v d t) :
    t.frame.intact=true ∧ Foreign.must v t=true := by
  obtain ⟨_,_,_,_,_,_,p,h,r,u,_⟩ := ok
  exact ⟨h,(Foreign.required_iff ..).mpr ⟨p,r,u⟩⟩

theorem totals (d z) (h : Consumed (sheet d).start z d.notice.what.amount) :
    z.net = min (min d.passive.b.units d.active.b.units) d.notice.what.amount ∧
    z.left+z.net=d.passive.b.units ∧ z.counter+z.net=d.active.b.units ∧ z.cash=0 := by
  obtain ⟨n,_,g,l,r,c,j,a⟩ := h
  simp only [sheet,Assets.start] at *
  omega

theorem lowered (v d cut z) (ok : single v d cut=some z)
    (no : reciprocal d.active.b d.passive.b=false) :
    (∃ t, d.delegated=some t ∧ t.frame.intact=true ∧ Foreign.must v.parties t=true ∧
      t.frame.proposal.what.giver≠d.passive.b.debtor) ∧
    z.net = min (min d.passive.b.units d.active.b.units) d.notice.what.amount ∧
    z.left+z.net=d.passive.b.units ∧ z.counter+z.net=d.active.b.units ∧ z.cash=0 := by
  obtain ⟨e,b⟩ := (one_iff ..).mp ok
  obtain ⟨t,i,j,x⟩ := special_only _ _ ((direction_iff ..).mpr e.2.1) no
  obtain ⟨u,m⟩ := integrity _ _ _ j
  exact ⟨⟨t,i,u,m,x⟩,totals _ _ b⟩

open Actor
def first := instruction true false
def next := {first with uid:=7,time:=⟨4,3⟩}
def story (xs : List (Item Order)) :=
  let t := {grant true with frame:={(grant true).frame with directions:=xs},due:=⟨6,0⟩}
  {good with passive:={good.passive with term:=.on ⟨6,0⟩},delegated:=some t}

theorem record :
    openClaims (story [next,first]) {}=none ∧
    openClaims (story [first,next]) {}=some ⟨40,0,0,60⟩ ∧
    openClaims (story []) {}=some ⟨40,0,0,60⟩ ∧
    openClaims (story [{first with time:=⟨8,1⟩}]) {}=none ∧
    openClaims (request 60 25 (some ⟨10,1⟩)) {}=some ⟨75,35,0,25⟩ ∧
    openClaims (request 120 125 (some ⟨10,1⟩)) {}=some ⟨0,20,0,100⟩ := by
  repeat' first | apply And.intro | rfl
end Dogma.Offset.ForeignClose
