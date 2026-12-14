/- Tercer candidato de −316 por seis primeros saltos de −16. -/
import ReducirAltura

namespace Alturas
open Copa Salidas SieteRelojes Fuego Retiro

def representante (t i : Nat) := 2^(71-4*i)*(3*t)-16
def cima (t i : Nat) := 3^(68-4*i)*t-1

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem tabla_seis : ∀ i : Fin 6,
    huella (71-4*i.val) 16=(1,67-4*i.val) ∧
    huella (71-4*i.val) 142=(1,61-4*i.val) ∧
    Resto15 316 16 78 (71-4*i.val) 3 := by decide +kernel

theorem par_menor {x t i : Nat} (hp : x%15=11) (hx : x+316=2^78*t) (hi : i<6) :
    let y := representante t i
    y%15=11 ∧ y<x ∧ iterar (71-4*i) y=cima t i ∧
    iterar (71-4*i) (destino y 1)=cima t (i+1) := by
  obtain ⟨ha,hb,hr⟩ := tabla_seis ⟨i,hi⟩
  have hlo := Nat.pow_le_pow_right (by decide : 0<2) (by clear hp hx; omega : 51≤71-4*i)
  have hup := Nat.pow_le_pow_right (by decide : 0<2) (by clear hp hx; omega : 71-4*i≤71)
  obtain ⟨y,hy,hp'⟩ := nace hp hx (by change 16<2^(71-4*i)*3; clear hp hx; omega) hr
  have he : representante t i=y := by unfold representante; rw [←hy,Nat.add_sub_cancel]
  have hu := datos ha y (3*t) hy
  have hv := visitante (d:=1) (datos hb) (by decide) (by decide) hy
  change iterar (71-4*i) y+1=3^(67-4*i)*(3*t) at hu
  change iterar (71-4*i) (destino y 1)+1=3^(61-4*i+2*1)*(3*t) at hv
  rw [←Nat.mul_assoc,←Nat.pow_succ,show (67-4*i).succ=68-4*i by clear hp hx hp'; omega] at hu
  rw [←Nat.mul_assoc,←Nat.pow_succ,show (61-4*i+2*1).succ=68-4*(i+1) by clear hp hx hp'; omega] at hv
  rw [he]
  refine ⟨hp',?_,Nat.eq_sub_of_add_eq hu,Nat.eq_sub_of_add_eq hv⟩
  change y<x
  change y+16=2^(71-4*i)*(3*t) at hy
  have ht := Nat.mul_le_mul_right (3*t) hup
  clear hp hp' hu hv
  omega

theorem seis {x t : Nat} (hp : x%15=11) (hx : x+316=2^78*t)
    (hs : ∀ i, i<6 → Primero (representante t i)) : Junta x (destino x 3) := by
  have ha := datos (show huella 78 316=(1,68) by decide +kernel) x t hx
  have hb := visitante (d:=3) (datos (show huella 78 230182=(1,38) by decide +kernel))
    (by decide) (by decide) hx
  have cadena : ∀ i, i≤6 → Junta (cima t 0) (cima t i) := by
    intro i hi
    induction i with
    | zero => exact ⟨0,0,rfl⟩
    | succ i ih =>
      obtain ⟨_,_,he,hf⟩ := par_menor (i:=i) hp hx (Nat.lt_of_succ_le hi)
      exact TresUnos.trans (ih (Nat.le_of_succ_le hi))
        ((tramo ⟨71-4*i,0,he⟩ ⟨71-4*i,0,hf⟩).mp (hs _ (Nat.lt_of_succ_le hi)))
  exact (tramo ⟨78,0,Nat.eq_sub_of_add_eq ha⟩
    ⟨78,0,Nat.eq_sub_of_add_eq hb⟩).mpr (cadena 6 (by decide))

#print axioms par_menor
#print axioms seis
end Alturas
