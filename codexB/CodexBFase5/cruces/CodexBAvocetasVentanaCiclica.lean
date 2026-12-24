import CodexBAvocetasUltimos

/- Codex B · R656 · Avocetas. Después de recortar se separan el estado finito, el residuo ternario y un único parámetro lineal. -/
namespace CodexBAvocetasVentanaCiclica
open Salidas (iterar sumar)
open Reinicios (peso)
open CodexBPesoDeUnaOrbitaAcotada (Acotada)
open CodexBAvocetasContraccion
open CodexBAvocetasUltimos
open CodexBAvocetasCopias (puntas)
open CodexBPendientesImpares (Cita)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {x y M P p q d j k e r : ℕ}

theorem levanta (h : Cita k (iterar d x) (iterar d y)) : Cita (d+k) x y := by
  obtain ⟨i,u,j,v,f⟩ := h
  exact ⟨d+i,by omega,d+j,by omega,by rw [sumar,sumar];exact f⟩

theorem recorta (a : 0<x) (u : Acotada x M) (l : p≤P) (f : q≤P)
    (b : 2^e*M<3^peso (d+radio M P e) x) :
    Cita (d+radio M P e+e) (rama x (d+radio M P e) p) (rama x (d+radio M P e) q) ↔
    Cita (radio M P e+e) (iterar d (rama x (d+radio M P e) p))
      (iterar d (rama x (d+radio M P e) q)) := by
  constructor
  · rw [puntas,puntas]
    exact Or.imp (acorta a u f b) (acorta a u l b)
  intro h
  rw [add_assoc]
  exact levanta h

def clave (z k c p : ℕ) := z+2^k*c*p
def lectura (z k c p e t : ℕ) := clave z k c p+2^(k+e)*(p*t)
def dato (z k r p e : ℕ) := lectura z k (r%2^e) p e (r/2^e)

theorem estado (d k x p e : ℕ) :
    iterar d (rama x (d+k) p) = dato (iterar d x) k (3^peso d x) p e := by
  rw [corta,dato,lectura,clave,pow_add]
  conv_lhs => rw [←Nat.mod_add_div (3^peso d x) (2^e)]
  ring

theorem localiza (a : 0<x) (u : Acotada x M) (l : p≤P) (f : q≤P)
    (b : 2^e*M<3^peso (d+radio M P e) x) :
    Cita (d+radio M P e+e) (rama x (d+radio M P e) p) (rama x (d+radio M P e) q) ↔
    Cita (radio M P e+e) (dato (iterar d x) (radio M P e) (3^peso d x) p e)
      (dato (iterar d x) (radio M P e) (3^peso d x) q e) := by
  rw [recorta a u l f b,estado _ _ _ _ e,estado _ _ _ _ e]

end CodexBAvocetasVentanaCiclica
#print axioms CodexBAvocetasVentanaCiclica.levanta
#print axioms CodexBAvocetasVentanaCiclica.recorta
#print axioms CodexBAvocetasVentanaCiclica.estado
#print axioms CodexBAvocetasVentanaCiclica.localiza
