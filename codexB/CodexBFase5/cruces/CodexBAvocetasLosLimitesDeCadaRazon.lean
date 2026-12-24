import CodexBAvocetasLaRazonEnUnaEscalaComun

/- Codex B · R1148 · Avocetas. Un encuentro en una rama de índice menor exige un factor mayor por al menos un cuarto. También se acota el factor por arriba a partir de la posición del bloque. -/
namespace CodexBAvocetasLosLimitesDeCadaRazon
open Salidas (iterar sumar)
open Reinicios (peso)
open CodexBAvocetasReflejo (retro simultanea)
open CodexBAvocetasPesoReflejado (cuenta comun)
open CodexBAvocetasLasDosEscalasDelReflejo (escala cae pos suelo tope)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElFinalVistoDesdeElOtroExtremo (extra adicion)
open CodexBAvocetasUnSextoDelFactor (seis)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasDecision (acierta lectura tablero)
open CodexBPendientesImpares (Cita)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H I J K L M N P Q R U V W X Y Z : ℕ}
open CodexBAvocetasCadaRelojConErrorDeUnaUnidad (Entre Reloj reloj)
open CodexBAvocetasLaRazonEnUnaEscalaComun (Razon causa)

def Rango (B K m : ℕ) :=
  16≤B ∧ 2≤m ∧ m≤B ∧ 4*B+1<(m-1)*3^K

def Ajuste (B m p q U V : ℕ) := Razon (B*p+m) (B*q+m) U V

theorem minimo (l : 16≤B) (a : m≤B) (i : p<q) (j : q≤3)
    (e : Ajuste B m p q U V) : 5*V≤4*U := by
  let x := B*p+m
  let y := B*q+m
  have f : y*V≤x*U+(U+V) := e.2
  have g : x≤3*B := by
    have := Nat.mul_le_mul_left B (by omega : p≤2)
    unfold x
    omega
  have z : x+B≤y := by
    have := Nat.mul_le_mul_left B (by omega : p+1≤q)
    rw [mul_add,mul_one] at this
    unfold x y
    omega
  have h : 5*(x+1)+4≤4*y := by omega
  apply Nat.le_of_mul_le_mul_left _ (show 0<x+1 by omega)
  calc
    _ = 5*(x+1)*V := by ring
    _ ≤ 4*(x+1)*U := by
      have t := Nat.mul_le_mul_right V h
      rw [add_mul,mul_assoc 4] at t
      rw [mul_assoc 4,add_mul,one_mul]
      omega
    _ = _ := by ring

theorem maximo (l : Rango B K m) (j : q≤3) (h : 0<V)
    (e : Ajuste B m p q U V) : U<3^K*V := by
  obtain ⟨a,b,c,d⟩ := l
  have r := Nat.mul_le_mul_left B j
  have g : (B*q+m+1)*V≤(4*B+1)*V := Nat.mul_le_mul_right _ (by omega)
  have u : (m-1)*U≤(B*q+m+1)*V := by
    have f := e.1
    have v := Nat.mul_le_mul_right U (Nat.le_add_left m (B*p))
    rw [add_mul,one_mul]
    rw [Nat.sub_mul,one_mul]
    omega
  have x := lt_of_le_of_lt (u.trans g) (Nat.mul_lt_mul_of_pos_right d h)
  rw [mul_assoc] at x
  exact Nat.lt_of_mul_lt_mul_left x

end CodexBAvocetasLosLimitesDeCadaRazon
#print axioms CodexBAvocetasLosLimitesDeCadaRazon.minimo
#print axioms CodexBAvocetasLosLimitesDeCadaRazon.maximo
