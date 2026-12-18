import Reinicios

namespace Veinte
open Salidas Reinicios
set_option maxRecDepth 6000
set_option maxHeartbeats 5000000

-- Orden de la tabla: padre, índice binario inicial, origen menor, término, sitio.
abbrev Fila := Nat × Nat × Nat × Nat × Nat
def tabla : List Fila := [
   (3099,87,48711807,351,87780260),
   (15775,106,59361407,275,106971185),
   (29799,78,43698303,315,78745763),
   (47599,72,40355967,291,72722765),
   (68635,30,16861311,351,30384632),
   (95335,21,11847807,315,21350135),
   (146847,120,67324031,275,121320092),
   (178671,86,48318591,291,87071672),
   (199707,44,24823935,351,44733539),
   (212383,63,35473535,275,63924464),
   (226407,35,19810431,315,35699042),
   (244207,29,16468095,291,29676044),
   (291943,106,59623551,315,107443577),
   (343455,77,43436159,275,78273371),
   (375279,43,24430719,291,44024951),
   (396315,1,936063,351,1686818),
   (423015,120,67586175,315,121792484),
   (461851,72,40749183,351,73431353),
   (540063,34,19548287,275,35226650),
   (571887,0,542847,291,978230)]

def control (r : Fila) : Bool :=
  let (a,t,m,c,y) := r
  let n := a+589824*t
  decide (0<a ∧ a<589824 ∧ t<128 ∧ 0<m ∧ m<n ∧
    256*m=243*n+c ∧ peso 23 n=15 ∧ peso 15 m=10 ∧
    iterar 23 n=y ∧ iterar 15 m=y)

theorem bases : tabla.length=20 ∧ (tabla.map Prod.fst).Nodup ∧ tabla.all control=true := by
  decide +kernel

theorem uniforme (a t m c y : Nat) (fila : (a,t,m,c,y) ∈ tabla) (v : Nat) :
    let n := a+589824*(t+128*v)
    let z := m+71663616*v
    0<z ∧ z<n ∧ 256*z=243*n+c ∧ peso 23 n=15 ∧ peso 15 z=10 ∧
    iterar 23 n=y+3^17*v ∧ iterar 15 z=y+3^17*v := by
  have h := List.all_eq_true.mp bases.2.2 _ fila
  unfold control at h
  dsimp only at h ⊢
  obtain ⟨_,_,_,hm,hz,hc,hn,hs,hy,he⟩ := of_decide_eq_true h
  rw [show a+589824*(t+128*v)=a+589824*t+2^23*(9*v) by omega,
      show m+71663616*v=m+2^15*(3^7*v) by omega]
  obtain ⟨hi,hw⟩ := alzar 23 (a+589824*t) (9*v)
  obtain ⟨hj,hp⟩ := alzar 15 m (3^7*v)
  rw [hw,hp,hi,hj,hn,hs,hy,he]
  exact ⟨by omega,by omega,by omega,rfl,rfl,by omega,by omega⟩

theorem piloto (v : Nat) :
    let n := 212383+589824*(63+128*v)
    let z := 35473535+71663616*v
    0<z ∧ z<n ∧ iterar 23 n=iterar 15 z := by
  have h := uniforme 212383 63 35473535 275 63924464 (by decide +kernel) v
  exact ⟨h.1,h.2.1,h.2.2.2.2.2.1.trans h.2.2.2.2.2.2.symm⟩

#print axioms bases
#print axioms uniforme
#print axioms piloto

end Veinte
