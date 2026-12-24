import CodexBAvocetasPesoReflejado

/- Codex B · R680 · Avocetas. En toda la fila de las V, una cita dentro de los cuatro pasos finales se explica por la señal exacta o por una llegada desde la derecha. Son excluyentes. -/
namespace CodexBAvocetasDosBordes
open Salidas (iterar sumar)
open Reinicios (peso)
open CodexBAvocetasFilaDeUves
open CodexBAvocetasDosParejas (salida)
open CodexBAvocetasContraccion (positivo)
open CodexBAvocetasReflejo (retro simultanea interior uno)
open CodexBAvocetasPesoReflejado (cuenta comun)
open CodexBAvocetasVentanaDeCuatro (potencias)
open CodexBAvocetasVentanaCiclica (levanta)
open CodexBPendientesImpares (Cita)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def W (j : ℕ) := 10+18*j
def Espejo (d i j : ℕ) := i+j+1=2^d
def Ventana (d i k : ℕ) := Cita 4 (iterar (d+1) (N d i (2*3^k)))
  (iterar (d+1) (N d i (3*3^k)))
def Adicional (d i k : ℕ) := Ventana d i k ∧ ¬Exacta d i k
def Derecha (d j : ℕ) := retro (d+1) (W j)=1 ∧ cuenta (d+1) (W j)%2=0

variable {d i j k : ℕ}

theorem suma (f : Espejo d i j) : V i+W j=2^(d+1)*9 := by
  rw [V,CodexBTodasLasClasesEnCadaLinea.linea,W,pow_succ]
  unfold Espejo at f
  omega

theorem unidad (f : Espejo d i j) :
    iterar (d+1) (V i)+retro (d+1) (W j)=3^(peso (d+1) (V i)+2) := by
  rw [simultanea (suma f),pow_add];rfl

theorem excluyentes (f : Espejo d i j) (t : retro (d+1) (W j)=1) :
    iterar (d+1) (V i)≠1 := by
  have a := unidad f
  have b : 9≤3^(peso (d+1) (V i)+2) :=
    Nat.pow_le_pow_right (n:=3) (i:=2) (by decide) (by omega)
  omega

theorem explicacion (f : Espejo d i j) (k : ℕ) :
    Ventana d i k ↔ Exacta d i k ∨ (k=0 ∧ Derecha d j) := by
  let w := peso (d+1) (V i)
  let z := iterar (d+1) (V i)
  have p : 0<z := positivo (positiva i) _
  have r : z<3^(w+2) := by
    have a := unidad f
    have h := CodexBAvocetasReflejo.vivo (y:=W j) (by unfold W;omega) (d+1)
    unfold z w
    omega
  have u : z<3^(w+(k+2)) := r.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have h : z+1=3^(w+(k+2)) ↔ (k=0 ∧ retro (d+1) (W j)=1) := by
    by_cases l : k=0
    · subst k
      have t : z+retro (d+1) (W j)=3^(w+(0+2)) := unidad f
      omega
    have b : 3^(w+2)<3^(w+(k+2)) := (Nat.pow_lt_pow_iff_right (by decide : 1<3)).mpr (by omega)
    omega
  rw [Ventana,traduce,traduce,salida,salida,potencias p u (by omega),h,reloj,Derecha,←comun (suma f)]
  unfold z w
  omega

theorem adicional (f : Espejo d i j) (k : ℕ) :
    Adicional d i k ↔ k=0 ∧ Derecha d j := by
  rw [Adicional,explicacion f]
  constructor
  · exact fun h=>h.1.resolve_left h.2
  intro t
  exact ⟨Or.inr t,fun u=>excluyentes f t.2.1 ((reloj ..).mp u).1⟩

theorem libres (t : Ventana d i k) : Libre d i k :=
  levanta (d:=d+1) t

end CodexBAvocetasDosBordes
#print axioms CodexBAvocetasDosBordes.suma
#print axioms CodexBAvocetasDosBordes.unidad
#print axioms CodexBAvocetasDosBordes.excluyentes
#print axioms CodexBAvocetasDosBordes.explicacion
#print axioms CodexBAvocetasDosBordes.adicional
#print axioms CodexBAvocetasDosBordes.libres
