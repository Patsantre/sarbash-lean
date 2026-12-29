import Dogma.BothPositions
set_option autoImplicit false
namespace Dogma.Bilateral
open Sale


theorem inRecord (d : DealFile) (r : Report) (ok : run d=some r) :
    twoSided d.terms.deal d.terms.seller d.terms.buyer .performances (sale d.terms)=true ∧
    (transfer d.terms).key ≠ (fee d.terms).key ∧ 0<d.terms.price ∧
    (sale d.terms).map (fun l => l.duty.answer) =
      [⟨d.terms.buyer,d.terms.seller,.doAct,.thing d.terms.thing,1⟩,
       ⟨d.terms.seller,d.terms.buyer,.doAct,.money d.terms.currency,d.terms.price⟩] := by
  obtain ⟨h,a,b,keys,p,_⟩ := ((sale_iff ..).mp ok).1
  have distinct : d.terms.seller ≠ d.terms.buyer := by rw [←a,←b]; exact h.1
  obtain ⟨u,_,v⟩ := two_links d.terms distinct
  exact ⟨u,keys,p,v⟩

def equalKeys := {terms with priceKey:=terms.articleKey}
def four := {pay with what:={pay.what with units:=4}}

theorem amounts_and_keys :
    twoSided 7 10 20 .performances (sale equalKeys)=true ∧
    admitted {exampleFile [] with terms:=equalKeys}=false ∧
    run {exampleFile [] with terms:=equalKeys}=none ∧
    run (exampleFile [four])=some ⟨⟨0,1,0⟩,⟨4,1,0⟩,10,4⟩ ∧
    run (exampleFile [give,four])=some ⟨⟨1,0,0⟩,⟨4,1,0⟩,20,4⟩ := by decide

end Dogma.Bilateral
