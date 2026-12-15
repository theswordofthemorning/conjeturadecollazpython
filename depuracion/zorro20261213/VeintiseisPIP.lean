/- Las 26 ternas PIPI de peso inicial 11 con plazo no uniforme.
   Una fila guarda el origen del corte 20, el menor derecho, su reloj
   y el parámetro que da 18 impares más. -/
import PrefijoPIP
import EjemplosArbol
namespace RamaImpar.PIP
open Salidas Reinicios Tardia
set_option maxRecDepth 40000
set_option maxHeartbeats 7000000

structure Fila where
  n : Nat
  m : Nat
  j : Nat
  k : Nat

def filas : List Fila := [
  ⟨4131867, 3922047, 12, 7631⟩,
  ⟨5914015, 1478503, 18, 254552⟩,
  ⟨8287335, 7866495, 12, 64806⟩,
  ⟨4766191, 4524159, 12, 15542⟩,
  ⟨8326171, 7903359, 12, 124139⟩,
  ⟨3044455, 2889855, 12, 181315⟩,
  ⟨4865439, 1216359, 18, 225425⟩,
  ⟨3717615, 3528831, 12, 248559⟩,
  ⟨5498271, 4639167, 15, 129292⟩,
  ⟨7277595, 6908031, 12, 95012⟩,
  ⟨9059743, 2013275, 21, 79789⟩,
  ⟨1995879, 1894527, 12, 152188⟩,
  ⟨7911919, 7510143, 12, 102923⟩,
  ⟨255391, 215487, 15, 245801⟩,
  ⟨6190183, 5875839, 12, 6552⟩,
  ⟨8011167, 2002791, 18, 50662⟩,
  ⟨6863343, 6514815, 12, 73796⟩,
  ⟨8643999, 7293375, 15, 216673⟩,
  ⟨986139, 936063, 12, 182394⟩,
  ⟨5141607, 4880511, 12, 239569⟩,
  ⟨3401119, 2869695, 15, 71038⟩,
  ⟨5180443, 4917375, 12, 36758⟩,
  ⟨1719711, 429927, 18, 138044⟩,
  ⟨571887, 542847, 12, 161178⟩,
  ⟨9426031, 8378695, 23, 110314⟩,
  ⟨2352543, 1984959, 15, 41911⟩]

def primerPar (n : Nat) := (n+4718592)%9437184
def segundoPar (n : Nat) := n+9437184*(iterar 20 n%2)
def primerImpar (n : Nat) := n%4718592

def control (f : Fila) : Bool :=
  let x := iterar 20 f.n
  let a := primerPar f.n
  let b := segundoPar f.n
  let c := primerImpar f.n
  let N := f.n+9*2^20*f.k
  decide (0<f.n ∧ f.n<9437184 ∧ peso 16 f.n=11 ∧ iterar 16 f.n%8=2 ∧
    peso 20 f.n=13 ∧ x+1=3*(x/3+1) ∧ 0<x/3 ∧ x/3<f.n ∧ x<2*f.n ∧
    0<f.m ∧ f.m<f.n ∧ iterar f.j f.m=3*x+2 ∧ peso f.j f.m≤16 ∧
    2^f.j*3^(16-peso f.j f.m)≤9*2^20 ∧ 2^18 ∣ iterar 20 N+1 ∧
    iterar 20 a<a ∧ peso 20 a=12 ∧ iterar 21 b<b ∧ peso 21 b=13) &&
  limpia 19 c 24 0 (peso 19 c+2) (iterar 19 c) &&
  limpia 38 N 43 0 (peso 38 N+2) (iterar 38 N)

set_option maxHeartbeats 240000000 in
theorem tabla : filas.all control=true := by decide +kernel

#print axioms tabla
end RamaImpar.PIP
