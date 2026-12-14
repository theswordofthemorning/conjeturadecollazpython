/- Vértice explícito para nueve exponentes y siete saltos. -/
import VerticeMersenne
namespace Vertice
open Salidas SieteRelojes PuentesP PruebaM TresUnos

def indice := 75134377992130906825632485127505416080073091341185606559
def w := 1738952876778861976126356937716136775965063406979265916729
def a := 529132289560985470185008518559217030927387079986015990752800664
def base (d : Nat) := 3^(32+d)*w-1
def fila (i : Nat) := destino (Nucleo 16180 w) i

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem resto_general (i n : Nat) (hi : i<2^188) (hc : Retiro.potencia (2^(188+3)) i=w) :
    9^(i+2^188*n)=w+2^191*(9^(i+2^188*n)/2^191) := by
  have hp := Banda.periodo 1 (i+2^188*n) 188
  rw [Nat.mul_one,Nat.mul_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,
      ←Retiro.potencia_mod _ i,hc] at hp
  have hh := Nat.mod_add_div (9^(i+2^188*n)) (2^(188+3))
  rw [hp] at hh
  exact hh.symm

theorem resto (n : Nat) : 9^(indice+2^188*n)=w+2^191*(9^(indice+2^188*n)/2^191) :=
  resto_general indice n (by decide) (by decide +kernel)

theorem datos_z : ∀ d : Fin 9, iterar 191 (base d.val)=a ∧
    peso 191 (base d.val)+(32+d.val)=132 := by decide +kernel

theorem datos_y : ∀ i : Fin 8, iterar 245 (fila i.val)=a ∧
    peso 245 (fila i.val)+(3+2*i.val)=132 := by decide +kernel

theorem valor {x y l p : Nat} (q : Nat) (hx : x=y+2^l*(3^p*q))
    (hc : iterar l y=a ∧ peso l y+p=132) :
    iterar l x=a+3^132*q := by
  rw [hx,trasladar,hc.1,←Nat.mul_assoc,←Nat.pow_add,hc.2]

#print axioms resto
#print axioms datos_z
#print axioms datos_y

theorem rama_z {j q d : Nat} (hj : 9^j=w+2^191*q) (hd : d≤8) :
    iterar 191 (Z (32+2*j+d))=a+3^132*q := by
  have hx := suma_uno (32+2*j+d)
  rw [show 3^(32+2*j+d)=3^(32+d)*9^j by
        rw [show 32+2*j+d=32+d+2*j by omega,Nat.pow_add,Nat.pow_mul],
      hj,Nat.mul_add,Nat.mul_left_comm _ (2^191)] at hx
  have hp : 0<3^(32+d)*w := Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)
  exact valor (l:=191) (y:=base d) (p:=32+d) q (by unfold base; omega)
    (datos_z ⟨d,by omega⟩)

theorem cambio {j q : Nat} (hj : 9^j=w+2^191*q) :
    Y j=Nucleo 16180 w+2^245*(27*q) := by
  have ha := (inicio (b:=16180) (t:=9^j) (by decide) (Nat.pow_pos (by decide))).1
  have hb := (inicio (b:=16180) (t:=w) (by decide) (by decide)).1
  have ht := congrArg (fun x => 2^54*(27*x)) hj
  rw [Nat.mul_add 27,Nat.mul_add (2^54),Nat.mul_left_comm 27 (2^191),
      ←Nat.mul_assoc (2^54) (2^191),←Nat.pow_add] at ht
  unfold Y
  omega

theorem rama_y {j q i : Nat} (hj : 9^j=w+2^191*q) (hi : i≤7) :
    iterar 245 (destino (Y j) i)=a+3^132*q := by
  apply valor (l:=245) (y:=fila i) (p:=3+2*i) q _ (datos_y ⟨i,by omega⟩)
  rw [cambio hj,Dirigir.desplazar,Nat.mul_left_comm (9^i) (2^245),Nat.pow_add,
      Nat.pow_mul 3, Nat.mul_comm (3^3),Nat.mul_assoc]
  rfl

#print axioms rama_z
#print axioms rama_y

theorem ejemplo (n : Nat) : Comun (indice+2^188*n) 8 7 191 := by
  let j := indice+2^188*n
  refine ⟨a+3^132*(9^j/2^191),fun i hi => rama_y (resto n) hi,?_⟩
  intro d hd
  have hv := rama_z (resto n) hd
  exact ⟨hv,by rw [sumar,cima]; exact hv,
    by rw [sumar,cima88 (by omega),Nat.add_sub_cancel]; exact hv⟩

#print axioms ejemplo
end Vertice
