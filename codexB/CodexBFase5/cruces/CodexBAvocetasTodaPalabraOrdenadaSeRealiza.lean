import CodexBAvocetasLasCotasDelComparador

/- Codex B · R1222 · Avocetas. Cada lista no creciente de letras entre cero y s se realiza en una columna con s pasos pares. Se incluye el índice auxiliar cero. -/
namespace CodexBAvocetasTodaPalabraOrdenadaSeRealiza
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite partes impar)
open CodexBAvocetasLaUltimaRamaNoPuedeBajar (Resiste pesado fuerte)
open CodexBAvocetasLasFirmasNuevasQueResisten (Nueva Dificil Salida Lista primera_impar testigo)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasElSumandoDeLaColumna (extra identidad)
open CodexBAvocetasLaVentanaDeLasCopias (valor)
open CodexBAvocetasElNumeroDeCopiasQuePermanecen (copias)
variable {l₁ l₂ l₃ : List ℕ} {c₀ c₁ c₂ c₃ : ℤ}
open CodexBAvocetasLeerLosImparesEnOrdenInverso (pares orden palabra suma reduce longitud ordenada constante formula)
open CodexBAvocetasUnCambioDeEstadoPorImpar (lee cambio balance quita lectura)
open CodexBAvocetasLaDivisibilidadDeLaDiferencia (comparar)
open CodexBAvocetasLasCotasDelComparador (Cabe inicial cabe acotado entre parcial)
open CodexBAvocetasLaFirmaDelSufijo (Paso elige sube)

def Realiza (s : ℕ) (l : List ℕ) (i : ℕ) := i<2^(s+l.length) ∧ palabra (s+l.length) i=l

theorem conserva (d i b : ℕ) : palabra d (i+2^d*b)=palabra d i := by
  induction d generalizing b with
  | zero => simp [palabra]
  | succ d ih =>
    rw [pow_succ,mul_assoc,palabra,palabra]
    have f := alzar d i (2*b)
    have l : (iterar d i+3^peso d i*(2*b))%2=iterar d i%2 := by
      rw [←mul_assoc,mul_comm _ 2,mul_assoc]
      omega
    rw [pares,pares,f.1,f.2,l,ih]

theorem anade (v : i<2^d) (l : e≤1) :
    ∃j, j<2^(d+1) ∧ palabra (d+1) j=
      (if e=0 then palabra d i else pares d i::palabra d i) := by
  obtain ⟨_,b,u,p,_⟩ := elige (peso d i) (iterar d i) l
  have r : i+2^d*b<2^(d+1) := by
    have s : 2^d*b≤2^d := by simpa using Nat.mul_le_mul_left (2^d) u
    rw [pow_succ]
    omega
  refine ⟨i+2^d*b,r,?_⟩
  rw [palabra,pares,pares,(alzar ..).1,(alzar ..).2,p,conserva]

theorem sube_par (u : Realiza s l₁ i) : ∃j, Realiza (s+1) l₁ j := by
  obtain ⟨j,r,p⟩ := anade u.1 (by decide : 0≤1)
  rw [ite_eq_left rfl,u.2] at p
  refine ⟨j,?_⟩
  rw [Realiza,show s+1+l₁.length=s+l₁.length+1 by omega]
  exact ⟨r,p⟩

theorem varios (g : ∃i, Realiza a l₁ i) (t : a≤s) : ∃j, Realiza s l₁ j := by
  induction s,t using Nat.le_induction with
  | base => exact g
  | succ n _ ih =>
    obtain ⟨i,h⟩ := ih
    exact sube_par h

theorem existe (g : orden s l₁) : ∃i, Realiza s l₁ i := by
  induction l₁ generalizing s with
  | nil =>
    exact varios (a:=0) (l₁:=[]) ⟨0,by simp [Realiza,palabra]⟩ (Nat.zero_le s)
  | cons a l ih =>
    rw [orden] at g
    obtain ⟨i,v⟩ := ih g.2
    obtain ⟨j,r,p⟩ := anade v.1 (by decide : 1≤1)
    have f := longitud (a+l.length) i
    rw [v.2] at f
    rw [ite_eq_right (by decide : (1:ℕ)≠0),pares,←f,v.2,Nat.add_sub_cancel] at p
    exact varios ⟨j,r,p⟩ g.1

end CodexBAvocetasTodaPalabraOrdenadaSeRealiza
#print axioms CodexBAvocetasTodaPalabraOrdenadaSeRealiza.conserva
#print axioms CodexBAvocetasTodaPalabraOrdenadaSeRealiza.anade
#print axioms CodexBAvocetasTodaPalabraOrdenadaSeRealiza.sube_par
#print axioms CodexBAvocetasTodaPalabraOrdenadaSeRealiza.varios
#print axioms CodexBAvocetasTodaPalabraOrdenadaSeRealiza.existe
